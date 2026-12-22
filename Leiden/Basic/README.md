# General mathematics

Lemmas that say nothing about network science, filed by field as Mathlib files them and named as
Mathlib would name them. They import only Mathlib.

| Module | Contents |
| --- | --- |
| [`Leiden.Basic.Combinatorics.FinpartitionSearch`](Combinatorics/FinpartitionSearch.lean) | a search through all partitions of `Fin n` that the kernel can run: each partition is reached by its lists of labels, with the sum of integer gains over the pairs of nodes that it puts together ([`Finpartition.Search.exists_of_search`](Combinatorics/FinpartitionSearch.lean#L169)). It decides the optimality of a partition in the examples |
| [`Leiden.Basic.Probability.MarkovChain`](Probability/MarkovChain.lean) | the process of a Markov chain on a finite set, built from its transition law with Mathlib's product measures (`exists_markovChain`); a process that leaves each state outside a set with a positive probability is almost surely not constant, from some time on, at such a state (`ae_not_eventually_eq`) |
| [`Leiden.Basic.Order.EventuallyConst`](Order/EventuallyConst.lean) | a sequence in a finite type, in which each step keeps the element or strictly increases a function of it, is constant from some index on ([`exists_forall_ge_eq_of_eq_or_lt`](Order/EventuallyConst.lean#L14)) |
