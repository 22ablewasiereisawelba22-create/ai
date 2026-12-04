# Lean 4 formalization

This is a machine-checked companion to version 1 of the research note. The
Lean files use path counts attached to distinct vertex occurrences. A
predecessor selection can take an occurrence at most once, even when two
vertices have the same count. Adding a vertex creates one edge for each
selected predecessor, and its count is the sum of their counts.

| Part of the paper | Lean result |
| --- | --- |
| Positional construction for every positive target | Construction.lean proves the existence of a non-source target with exactly $K$ paths for every base $F_r$, $r\ge4$. For $q$ base-$F_r$ digits, the edge bound is $2F_r-3+(q-1)(2r-2)$, and the digit count satisfies $F_r^{q-1}\le K<F_r^q$. |
| The counterexample to the 1985 recurrence | Counterexample.lean proves that every ordered path-count program of at most 29 edges stays below $1143$. A 30-edge witness reaches $1220$, and a 31-edge witness reaches exactly $1143$. Thus the predicted second target falls short of the claimed two extra edges. |
| Local inequalities for the lower bound | Binary.lean proves the bound on a nonmaximal binary sum, the paired raw loss bound, and the two coefficient inequalities obtained by clearing denominators in the golden-ratio charge. |

The general budget inequality used in the counterexample is
$11^m K\le14^m$ for ordered programs. Capacity.lean proves it by an
integer potential and Ordered.lean proves that legal predecessor
selections obey its hypotheses. The paper explains how sorting a trimmed
DAG by path count, with ties broken topologically, gives an ordered
program. The density-one limit and its global counting argument are
given in the paper and are outside the Lean proof above.

## Reproduce the checks

Run with Lean 4.19.0 using the version pinned in lean-toolchain.
The core project uses Lean's bundled libraries.

    lake build

The build prints the axiom dependencies of the main results. The terms
were checked by the Lean kernel. OpenAI Codex assisted with writing and
verifying the formalization.
