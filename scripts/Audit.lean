module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Leiden/`, the
-- Solution in `palomar/`, but not the Challenge, which holds a copy of the definitions under the
-- library's names, and every module of the libraries that this repository requires. Generate the
-- lines with
--   { find Leiden -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in NetworkScience NetSciCommunityDetection; do
--       (cd .lake/packages/$p && { [ ! -d $p ] || find $p -name '*.lean'; } && ls $p.lean)
--     done; } | sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all Leiden.Basic.Combinatorics.FinpartitionSearch
import all Leiden.Basic.Probability.MarkovChain
import all Leiden.Bounds.Optimality
import all Leiden.Bounds.Resolution
import all Leiden.Defs
import all Leiden.Guarantees.Asymptotic
import all Leiden.Guarantees.EachIteration
import all Leiden.Guarantees.Examples
import all Leiden.Guarantees.MoveNodesFast
import all Leiden.Guarantees.Properties
import all Leiden.Guarantees.Refinement
import all Leiden.Guarantees.StableIteration
import all Leiden.Guarantees.Subnetwork
import all Leiden.Louvain.Checker
import all Leiden.Louvain.Examples
import all Leiden.Louvain.Guarantees
import all Leiden.Notation.Aggregate
import all Leiden.Notation.Edges
import all Leiden.Notation.Induce
import all Leiden.Notation.Move
import all Leiden.Notation.Multigraph
import all Leiden.Notation.Quality
import all Leiden.Probability.Convergence
import all Leiden.Probability.Isomorphism
import all Leiden.Probability.Laws
import all Leiden.Probability.Termination
import all Leiden.Reachability.Greedy
import all Leiden.Reachability.IntegerGains
import all Leiden.Reachability.NonDecreasing
import all Leiden.Solution
import all NetSciCommunityDetection
import all NetSciCommunityDetection.LocalMoving
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every claim of the paper, this prints the axioms it depends on. It then checks every declaration
of the library, of the libraries that this repository requires, and the theorems that Palomar's
comparator checks. The run fails if any of them depends on an axiom other than Lean's standard
`propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the axiom `sorryAx`).

It also writes the *route* of every claim to `.lake/route_deps.tsv`: the other claims that its proof
uses, found by following the proof through the library's helper lemmas and stopping at the paper's
claims, together with the label that the result's docstring names in backticks. `route_check.py`
compares these routes with the results that the paper's proofs cite
(`docs/Leiden/paper_routes.tsv`).

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work that the paper's proofs use, with a short label: none. The traversal
would stop at them. -/
meta def externalResults : List (String × Name) :=
  []

/-- The claims of the paper, in the order of `docs/Leiden/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("eq:CPM", ``Leiden.quality_cpm),
   ("aggregate-multigraph", ``Leiden.aggregate_multigraph),
   ("quality-aggregate", ``Leiden.Graph.quality_aggregate_bot),
   ("disconnected-gain", ``Leiden.Graph.delta_pos_of_disconnected),
   ("split-components", ``Leiden.Graph.quality_lt_splitComponents),
   ("recursive-size", ``Leiden.setSize_aggregate_cpm),
   ("recursive-size-example", ``Leiden.recursiveSize_example),
   ("eq:modularity", ``Leiden.quality_modularity),
   ("modularity-aggregate", ``Leiden.size_aggregate_modularity),
   ("resolution-monotone", ``Leiden.resolution_antitone),
   ("resolution-communities", ``Leiden.resolution_card),
   ("resolution-threshold", ``Leiden.density_threshold),
   ("fast-first-visit", ``Leiden.visit_moveStep_iff),
   ("merge-likely", ``Leiden.mergeWeight_lt),
   ("split-gain", ``Leiden.split_community),
   ("split-tie", ``Leiden.split_tie),
   ("split-missed", ``Leiden.split_missed),
   ("example-benefits", ``Leiden.example_benefits),
   ("example-louvain", ``Leiden.example_louvain),
   ("louvain-disconnected", ``Leiden.louvain_disconnected),
   ("example-split", ``Leiden.example_split),
   ("louvain-guarantees-fail", ``Leiden.louvain_guarantees_fail),
   ("louvain-badly-connected", ``Leiden.louvain_badlyConnected),
   ("louvain-iterated", ``Leiden.louvain_iterated),
   ("louvain-unweighted", ``Leiden.louvain_unweighted),
   ("louvain-modularity", ``Leiden.louvain_modularity),
   ("move-nodes-optimal", ``Leiden.MoveNodes.nodeOptimal),
   ("louvain-separated", ``Leiden.louvain_separated),
   ("louvain-strict", ``Leiden.LouvainIteration.eq_or_lt),
   ("louvain-node-optimal", ``Leiden.louvain_nodeOptimal),
   ("louvain-stable", ``Leiden.louvain_stable),
   ("louvain-converges", ``Leiden.louvain_converges),
   ("louvain-no-repair", ``Leiden.LouvainIteration.exists_le),
   ("reach-any", ``Leiden.exists_moveSequence),
   ("thm:optimal_seq", ``Leiden.theorem1),
   ("greedy-non-decreasing", ``Leiden.IsGreedySequence.quality_le),
   ("greedy-unreachable", ``Leiden.greedy_example),
   ("non-decreasing-not-greedy", ``Leiden.exists_nonDecreasing_not_greedy),
   ("subset-optimal-not-optimal", ``Leiden.subsetOptimal_not_isOptimal),
   ("greedy-modularity", ``Leiden.greedy_modularity),
   ("uniform-density-edges", ``Leiden.uniformlyDense_iff),
   ("subset-optimal-uniform", ``Leiden.SubsetOptimal.uniformlyDense),
   ("subset-optimal-node", ``Leiden.SubsetOptimal.nodeOptimal),
   ("subset-optimal-separated", ``Leiden.SubsetOptimal.separated),
   ("uniform-subpartition", ``Leiden.UniformlyDense.subpartitionDense),
   ("subpartition-connected", ``Leiden.SubpartitionDenseSet.connectedSet),
   ("subpartition-node", ``Leiden.SubpartitionDenseSet.delta_singleton),
   ("subpartition-not-node", ``Leiden.subpartitionDense_not_nodeOptimal),
   ("connected-ordinary", ``Leiden.ConnectedSet.isConnected),
   ("connected-not-gamma", ``Leiden.connected_not_connectedSet),
   ("optimal-subset-optimal", ``Leiden.IsOptimal.subsetOptimal),
   ("lem:move_nodes_fast1", ``Leiden.lemma2),
   ("lem:move_nodes_fast2", ``Leiden.lemma3),
   ("fast-not-optimal", ``Leiden.moveNodesFast_not_nodeOptimal),
   ("iteration-not-optimal", ``Leiden.leidenIteration_not_nodeOptimal),
   ("thm:gamma_separation", ``Leiden.theorem4),
   ("thm:gamma_connectedness", ``Leiden.theorem5),
   ("leiden-connected", ``Leiden.leiden_isConnected),
   ("isolated-disconnected", ``Leiden.leiden_disconnected_isolated),
   ("strict-improvement", ``Leiden.LeidenIteration.eq_or_lt),
   ("thm:subpartition_gamma_density", ``Leiden.theorem6),
   ("thm:node_optimality", ``Leiden.theorem7),
   ("stable-improvable", ``Leiden.stable_improvable),
   ("lem:convergence", ``Leiden.lemma8),
   ("lem:minimal_non_optimal_subset", ``Leiden.lemma9),
   ("lem:find_optimal", ``Leiden.lemma10),
   ("thm:subset_optimality", ``Leiden.theorem11),
   ("cor:uniform", ``Leiden.corollary12),
   ("law-support", ``Leiden.leidenLaw_ne_zero_iff),
   ("leiden-stops", ``Leiden.sum_leidenLaw),
   ("leiden-converges", ``Leiden.leiden_converges),
   ("def:intersection", ``Leiden.mem_parts_inf_iff),
   ("not-together", ``Leiden.not_together_both),
   ("lem:diff_partition", ``Leiden.lemma13),
   ("thm:bound_external_edges", ``Leiden.theorem14),
   ("bound-fails", ``Leiden.bound_fails),
   ("eq:bound_weighted", ``Leiden.bound_weighted),
   ("eq:bound_weighted", ``Leiden.bound_weighted_printed),
   ("bound-modularity", ``Leiden.bound_modularity),
   ("trivial-bound", ``Leiden.trivial_bound),
   ("bound-missing-links", ``Leiden.bound_eq_missing_links),
   ("bound-missing-links", ``Leiden.bound_missing_links),
   ("bound-stable", ``Leiden.bound_asymptoticallyStable)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Leiden/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``LeidenChallenge.quality_cpm,
   ``LeidenChallenge.quality_modularity,
   ``LeidenChallenge.quality_aggregate_bot,
   ``LeidenChallenge.theorem1,
   ``LeidenChallenge.greedy_example,
   ``LeidenChallenge.louvain_separated,
   ``LeidenChallenge.louvain_nodeOptimal,
   ``LeidenChallenge.louvain_disconnected,
   ``LeidenChallenge.louvain_badlyConnected,
   ``LeidenChallenge.exists_leidenIteration,
   ``LeidenChallenge.theorem4,
   ``LeidenChallenge.theorem5,
   ``LeidenChallenge.leiden_isConnected,
   ``LeidenChallenge.theorem6,
   ``LeidenChallenge.theorem7,
   ``LeidenChallenge.lemma8,
   ``LeidenChallenge.theorem11,
   ``LeidenChallenge.corollary12,
   ``LeidenChallenge.leidenLaw_ne_zero_iff,
   ``LeidenChallenge.sum_leidenLaw,
   ``LeidenChallenge.exists_isLeidenProcess,
   ``LeidenChallenge.leiden_converges,
   ``LeidenChallenge.theorem14]

/-- The declarations that the documents and the module docstrings cite besides the paper's claims
and the Challenge's theorems. -/
meta def documentedResults : List Name :=
  [``Leiden.exists_leidenIteration,
   ``Leiden.exists_isLeidenProcess]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Leiden` (the library and the
Solution), but not the Challenge, or of a library that this repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Leiden).isPrefixOf m && m != `Leiden.Challenge) ||
    (`NetworkScience).isPrefixOf m || (`NetSciCommunityDetection).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) ++ documentedResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
