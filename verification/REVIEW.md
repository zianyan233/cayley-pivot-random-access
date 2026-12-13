# Scope and proof cross-check

## Which question?

The last bullet of §9 in the [accepted manuscript](https://wrap.warwick.ac.uk/177074)
of Merino and Mütze, [SIAM J. Comput. 53 (2024), 1257–1292](https://doi.org/10.1137/23M1612019),
offers efficient ranking and unranking as a concrete criterion for an
ordering of the spanning trees of a complete graph by edge exchanges:
“certainly efficient ranking and unranking algorithms would be desirable.”
The paper here supplies a single such order, with the stronger common-endpoint
requirement of [Liu, Wong, Lam and Im](https://arxiv.org/abs/2510.22662).
Their existence and generation results are prior work. Their separate
question on ranking GenG for general graphs is **not** answered here.

The framework link uses the definition of a binary graph in §3 and
Theorem 5 of the accepted manuscript. A binary vertex name need not be
an edge-incidence vector. The test answers, read from right to left,
give an injective encoding with suffix classes contiguous in the path.
The order-induced tie rule in that theorem is not a locally efficient
successor algorithm. Nor do we infer rank or unrank from that theorem.

## Checks against the formal development

All names below refer to [Cayley.lean](../lean/Cayley.lean), under
`RandomAccess`.

1. **Universe.** `Tree` requires a set of exactly $n-1$ two-element
   sets and a crossing edge for every nonempty proper cut. This is
   connectedness on all labels, not merely the labels touched by the
   edges. `orient_surj` and `orient_inj` show that erasing directions
   is a bijection on legal root states. Root 0 is an implementation
   choice, not a restriction on the unrooted trees.
2. **Contraction.** `Node.ok` includes both the cut condition and
   agreement off the free set. `lower`, `raise` and `down_iff` check both
   directions of contraction. A contracting target in the removed
   component is excluded. The exterior expands by the entire removed
   component exactly when the target was exterior. `total_mass`
   and `exact_size` check the mass calculation. No equal-block
   assumption is made.
3. **Endpoint induction.** `Node.fat` needs at least two exterior
   labels, a nonempty active set, a legal target and unequal ends.
   `Node.narrow` needs a singleton exterior and different distinguished
   coordinates. The terminal cases `grid_order` and `narrow_two`
   account for labels other than the active representatives. At a
   collision in the final bridge, the mixed tuple is used only with
   at least two remaining coordinates. Reversing the final path is
   necessary in this case.
4. **Coverage, not merely adjacency.** `Path.cat` joins disjoint
   families with a pair of coordinates separating the two branches.
   `Index.read` and `Index.write` are the two inverse laws. In
   particular an omitted tree or a repeated tree would violate one
   of them. The width at the root is $n^{n-2}$.
5. **Cycle.** `Pivot` requires unequal edges meeting at a vertex and
   equality of both remainders after erasing those edges. `pivot_step`
   handles internal transitions. At the seam, the common edge between
   the two distinguished vertices is reoriented. `pivot_seam` proves
   the exchange after erasing orientations, not a one-parent claim
   at the seam. Both hold for the smallest case $n=3$ in the sense
   of the theorem: single-parent internal steps and an undirected wrap.
6. **Index and representation.** `Plan.look` and `Plan.find` reflect
   a zero-based index by $w-1-i$ on a reversed block of width $w$.
   `Access` ties them to the same `Index`, not two unrelated
   enumerations. `Plan.distinguishes` and `Plan.interval` prove the
   coding properties for a depth bounded by the number of possible
   two-coordinate marks. The final theorem is `indexed_pivot_code`.
7. **Uniformity and scope.** The formal routing plan is a finite
   mathematical tree; it need not have polynomial total size.
   Materializing it would not give the claimed uniform algorithm.
   Section 4 instead computes a level from the current component
   colours, the endpoints and constant-size bridge descriptions.
   It instantiates the allowed choices in a fixed way. Only the selected
   child is expanded. Each nonterminal block width is a short coefficient
   times one common power of $n$. A single division locates a block
   before a scan of the short coefficients. At the base, at most $2n$
   arrays are scanned. These are arguments about the algorithm, not
   machine-checked time bounds or extraction of executable code from Lean.

## Independent tests

- [trees.py](trees.py) constructs the full comparison sets by Prüfer
  decoding and checks exactly one removal from each of the parent-array
  and undirected-edge sets per index. It tests inverse ranks, one-parent
  internal transitions, all cyclic undirected pivots, prefix intervals
  in query order, and distinct padded words. It also probes larger
  indices in both directions. See [trees.json](trees.json).
- [residuals.py](residuals.py) enumerates candidate parent functions
  on small weighted states and tests root reachability directly. It
  compares every allowed pair of endpoints in these profiles against
  an expansion of the implementation's blocks, including width checks.
  All four grid cases and 60 reversed mixed bridges occur.
  See [residuals.json](residuals.json).

The numerical tests do not establish the general theorem. The
[recorded Lean output](lean-check.txt) contains all 98 audit queries.

