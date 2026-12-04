# The Excess Edge Cost of Prescribed Path Counts in Directed Acyclic Graphs

Research note, version 1, 4 December 2026.

[Read the paper (PDF)](dag-path-edge-defect.pdf) · [LaTeX source](dag-path-edge-defect.tex) · [Verification script](verify.py)

For a simple directed acyclic graph, let $e(K)$ be the minimum number of edges needed for exactly $K$ paths from a specified source to a specified sink. Let $b(K)$ be the minimum for at least $K$ paths. The paper proves an upper bound of order $\log K/\log\log K$ on $e(K)-b(K)$ for all sufficiently large $K$, and a matching lower bound for a set of natural density one. The growth scale of the first target requiring at least $d$ extra edges is $\log K_d=\Theta(d\log d)$. This addresses a question raised by Zikan and Schmeichel. [1985 paper](https://www.fq.math.ca/Scanned/23-1/zikan.pdf#page=4)

Run the checks using Python 3 and its standard library.

    python verify.py

The script verifies 150 ordered-cone inequalities with exact rational arithmetic and counts the paths of the finite example with 31 edges and 1,143 paths. To recompile the PDF, run Tectonic on the LaTeX source.

    tectonic dag-path-edge-defect.tex

OpenAI Codex assisted with mathematical exploration, proof development, drafting, implementation, and verification. The research note is circulated for open review.

## Machine-checked proofs

[Lean 4 sources and reproduction instructions](formalization/) for the general Fibonacci construction, the 1985 conjecture counterexample, and local lower-bound lemmas.
