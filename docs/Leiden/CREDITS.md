# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who chose the paper, asked for its formalization with the
  skill below, set the conventions of the collection that it follows, and asked for its publication.
- Formalization: Claude Code 2.1.354, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and for the sub-agents, in one session. One sub-agent,
  which wrote nothing in the repository, used Claude Opus 5.5 (`claude-opus-5-5`) for part of its
  calls.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, a
  local copy of the maintainer's.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus 5.6)
  checked the statements against the TeX source before the proofs, the proofs against the paper's
  after them, the account of the literature against the works it describes, and the report's
  findings against the TeX source.

## First formalization (2026-12-21)

How it was made:

- The main session read the paper's TeX source (arXiv 1810.08473v3), listed its claims, and checked
  the examples and the claims that looked doubtful numerically, among them the resolution and the
  number of communities, the bound of Theorem 14 for `γ > 1`, the connectivity of communities with
  isolated nodes, and the definition of asymptotic stability. A sub-agent searched for later
  versions, errata, earlier formalizations and later work.
- The main session wrote the definitions, every statement and the Challenge, committed as the
  baseline. An independent sub-agent checked them against the TeX source. It found no false
  statement, and asked for the counterexample with isolated nodes, for the split of a community
  inside a larger graph, for the failure of node optimality after one iteration, and for more
  precise docstrings.
- Sub-agents proved the library in parallel, by parts: the Louvain algorithm; the examples and the
  searches through move sequences; the probabilities; the properties, the quality function, Theorem
  1 and the bounds. The main session proved Appendix D (Lemmas 2 to 10, Theorems 4 to 11) and the
  claims added after the check of the statements.
- The sub-agent that had checked the statements compared the proofs with the paper's. The main
  session then rewrote the proof of Lemma 8 and the example of a recursive size by the paper's
  arguments, completed the table of routes, and connected the graphs of the formalization to the
  multigraphs of `NetworkScience`.
- The main session wrote the audit, the Solution and the documents, and ran the audit of the axioms,
  the route check and Comparator. An independent sub-agent checked the report's findings. It showed
  that the paper's argument for the unweighted example of Appendix B works, where the first proof
  had used another graph, and found a claim on the iterated Louvain algorithm that had no statement;
  the main session proved both. Another sub-agent checked the account of the literature and found
  the earlier Lean model of the two algorithms.

Figures, from 2026-12-21 22:28 PST (2026-12-22 06:28 UTC) to the commit that completes the report,
2026-12-21 23:53 PST (2026-12-22 07:53 UTC), from the session transcript:

- elapsed time: 1.4 h;
- sub-agents: 9, at most 5 running at once, 2.6 h of work in total;
- tool calls: 520 by the sub-agents, 328 by the main session;
- tokens, sub-agents: 0.71M output, 3.22M input, 50M cache reads; main session: 0.50M output, 1.99M
  input, 47M cache reads;
- model calls: Claude Opus 5.6, 259 by the sub-agents and 207 by the main session; Claude Opus 5.5,
  46 by the sub-agent named above.
