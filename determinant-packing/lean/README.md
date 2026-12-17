# Integer hulls in Lean 4

The elementary determinant theorem is Theorem 2 of *Counting and computing integer hulls*.

The statement is Delta.linear_delta in LinearDelta.lean. For a full column rank
integral matrix A and integral right-hand side b, let D bound the absolute
determinants of every ordered selection of n rows. The proof gives finiteness
and the inequalities

    number of extreme points of the real convex hull of feasible lattice points
      ≤ number of feasible lattice points admitting no nonzero symmetric integral step
      ≤ ((5n + 1)/r)^n (4n)^n D / r^n,   r = 1/(2n + 2).

No boundedness hypothesis is needed. Rounding a real right-hand side, the
sharper dimension dependence, lower bounds, algorithms and mixed extension
are outside this particular declaration.

## Reproduction

From this directory with elan, git and bash installed, run

    bash verify.sh

The script fetches the pinned Mathlib and its cache via Lake. For an existing
checkout with matching Mathlib commit and prebuilt dependencies, use

    MATHLIB_PACKAGES=/absolute/path/to/.lake/packages bash verify.sh

The second route was tested locally. The directory should contain mathlib and
its sibling packages. The script checks the Mathlib commit, compiles each module
into a fresh temporary directory with warnings as errors and prints the
selected declarations’ axiom dependencies. Compare with check.log. Expect only propext,
Classical.choice and Quot.sound. No compiled project modules are distributed.

[Detailed proof status](COVERAGE.md)

## Reading order

* Imports. Mathlib dependencies.
* Base. Matrix and volume lemmas.
* Literature. Explicit geometric hypotheses with the bibliography keys in references.tex. No theorem is postulated as a Lean axiom.
* Local. Feasibility, irreducibility, normalized bases and local estimates.
* Pack. Packing and integration.
* LinearDelta. Multiplicity, finite subsets, extreme points and final theorem.

* Dyadic and Corner. Theorem 10, including summability over the entire nonnegative fiber, with boxes that may be larger than the least enclosing dyadic box.
* Cover. The unrounded box criterion and finite product-test summation under the supplied score hypotheses.
* Transfer. Finite summation over a family of injective maps into fibers and the multiplicity threshold inequality. The geometric inputs in Theorem 11 are external.
* Arithmetic. The rational dimension-26 multiplier, squared comparison, and column proportion calculation.
* Radial. Cancellation at one threshold and a pointwise bound for the radial integrand. The later files prove integration under the stated volume hypotheses.
* Prune and Listing. Exact signed-coordinate queries and finite-input hull generation and pruning.

* Levels and Objective. Finite summation over thresholds followed by integration, conditional on the geometric estimates listed in Appendix D.
* Polar. Translation on the actual normalized row hull and the shifted-center bound.

* BetaMoment, GaugeMoment and Profile. Exact integration of the radial polynomial on a compact convex body with zero in its interior.
* Supply. The overlap volume is integrable and its integral is the square of the row hull volume divided by two to the ambient dimension.
* Weighted. Radial.packed_count and Radial.mahler_count combine the preceding results under geometric and height hypotheses.

* Endpoints. Rounding down a real right-hand side, the corresponding elementary bound and the dimension-one theorem without a rank assumption.
* Support and UnitBody. Supporting vector, height bounds, strict polar test, lattice separation and the Minkowski volume bound.
* Tiles, Lens and GeometricPack. Disjointness, volume, containment and threshold packing using UpperProduct.
* Signed, Boundary and HullDet. Full-dimensional signed row hulls, equal open and closed polar volumes and extension of minor bounds by multilinearity.
* Scale and ConeMoment. Exact radial moments for compact convex sets containing zero, including the case of zero on the boundary.
* JoinBody and Sections. Two slices of the convex hull of the copies of L in complementary coordinate spaces.
* Reflected. Radial.reflected_volume proves the Rogers–Shephard bound by comparing these slices. Radial.signed_reflection applies it to finite spanning row systems.
* Sharp and Formulas. The count in terms of the signed hull volume, the determinant bound and both exact coefficients.

* Residue and Ellipsoid. Carathéodory reduction to one residue class, symmetric quadratic steps and the parity-class maximum.
* LayerRank, Expose and LayerVertex. Binary rank tests, divisibility, the weighted objective and the resulting extreme point.
* Grid. Supporting plane, equality set and an integral inverse for the active rows.
* BoxRank. Injectivity on the rounded box and occupancy one.
* Binary. Vertex characterization and count for groups annihilated by two.

## Remaining assumptions for Theorem 3

The geometric assumptions are explicit Lean arguments. They do not appear in the axiom list. Radial.geometric_count requires LowerProduct (symmetric Mahler or Kuperberg) and UpperProduct (polar finiteness and Blaschke–Santaló). Radial.sharp_delta adds BodyVolume (the general determinant-volume theorem). Radial.mahler_delta and Radial.kuperberg_delta specialize the lower bound. The final decimal constants are not certified.

Read Appendix D of the paper for the correspondence between hypotheses and formal statements. check.log contains the clean build output. The source manifest in the parent directory identifies the tested files.
