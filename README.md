# Random access to a cyclic pivot Gray code for labelled trees

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25142719.svg)](https://doi.org/10.5281/zenodo.25142719)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)

**Yuanhongde Wang** · [Preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Formal proof](lean/Cayley.lean) · [Proof review](verification/REVIEW.md)

Can we jump to a specified tree in a minimal-change listing of all
spanning trees of the complete graph, or find its position, without
generating everything that comes before it?

**Yes.** For $n \ge 3$, the order is cyclic. Each step, including the
last-to-first step, deletes one edge and inserts a different edge
meeting it at a vertex. Both directions of random access take
$O(n^2)$ short-word operations and $O(n)$ arithmetic operations on
integers of $O(n\log n)$ bits. Neither query needs a precomputed list.

**Problem source:** [SICOMP 2024 · §9, final question](https://wrap.warwick.ac.uk/id/eprint/177074/7/WRAP-traversing-combinatorial-0-1-polytopes-optimization-Mutze-2023.pdf#page=32)

This addresses the complete-graph ranking and unranking target in the
last question of §9 of [Merino and Mütze](https://doi.org/10.1137/23M1612019)
([accepted manuscript](https://wrap.warwick.ac.uk/177074)).
It is a different order from the constant-amortized-time generator of
[Liu, Wong, Lam and Im](https://arxiv.org/abs/2510.22662). We do not claim
the first pivot listing, rank their GenG order, or impose constant
amortized delay. The suffix-interval property is for our adaptive
binary encoding, not the usual edge-incidence vector.

## Construction

Orient the tree toward vertex 0. Choosing one parent contracts a component.
If $k$ parent coordinates remain active and the root component has
$q$ labels, there are exactly $qn^{k-1}$ completions. Two endpoint
lemmas make the unequal blocks meet at one-coordinate changes. Their
sizes let both queries descend into just one block per level.

```python
from cayley import rank, unrank

p = unrank(7, 12345)
assert rank(p) == 12345
```

Vertices and indices start at zero. The result is a parent tuple with
`p[0] == 0`. The undirected edges are `{i, p[i]}` for `1 <= i < n`.

## Verification

- [Cayley.lean](lean/Cayley.lean) proves the finite combinatorics,
  both inverse laws, cyclic pivots and the suffix-interval property.
  The final theorem is `RandomAccess.indexed_pivot_code`.
  The uniform cost analysis is in the paper; it is not a machine-code
  verification of [the implementation](cayley.py).
- [Audit.lean](lean/Audit.lean) checks 98 declarations.
  [Recorded output](verification/lean-check.txt) uses no axioms beyond
  `propext`, `Classical.choice` and `Quot.sound`.
- [Prüfer decoding](verification/trees.py) independently checks all
  18,247 trees for $3 \le n \le 7$, plus selected larger queries.
  [Residual checks](verification/residuals.py) cover 2,465 paths
  over 79 weight profiles. These finite tests do not replace a proof.

An [independent replay](verification/independent-cayley.py) also checks 18,247 trees and 525 larger queries. Run it from the repository root with `PYTHONPATH=. python3 -B verification/independent-cayley.py`.

With Python 3.10+ and Lean's toolchain manager installed:

```sh
(cd lean && lake exe cache get $(awk '/^import / {print $2}' Cayley.lean))
bash verification/verify.sh
```

The toolchain and Mathlib are pinned to **v4.33.1**. Python uses
only the standard library. To rebuild the paper, run `pdflatex main.tex`
twice in `paper/`.

This is an independent preprint, not a peer-reviewed publication. Research,
proof drafting and formal verification used AI assistance.

## Citation and license

See [CITATION.cff](CITATION.cff) and the [MIT license](LICENSE).

