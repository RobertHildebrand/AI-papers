# Audit of critical regions on restricted parameter domains

## Conclusion

I found no counterexample to the fixed-domain exponent rule in Theorem 5. The proof has been rewritten to avoid the original small-grid placement argument. The two-sided estimate in Theorem 6 now has explicit constants and a Lean proof. The unconditional passage from arbitrary rational inequalities to the hypotheses of that theorem is still a written argument. Theorem 5 should not be described as completely formalized.

The optimization is over all finite nonempty feasible generator subsets of a fixed allowed set with an exact rectangular objective image. An individual LP can have fewer regions. A grid enclosure alone supplies only an upper bound. The constants for the general theorem can depend on the actual domain, including its rational orientation.

## Proof checks and changes

| Point checked | Finding | Evidence |
|---|---|---|
| Directions on boundaries and at infinity | A finite family of strict inequalities remains valid in an open neighborhood. A zero direction cannot win against a competitor. In the singleton case any available chart direction suffices. | Sector.closure_wins |
| Ordering a parameter | Both charts have the same closed cone. The proof perturbs inward before dividing by a coefficient that might vanish. | Sector.both_rays, Sector.order_eq |
| Multiple cover pieces | Assign each selected witness to one piece. The largest piece suffices up to the number of pieces. The reverse uses inclusion of directions in the closure. | Sector.finite_cover, conditional on cover |
| Rank collapse | Greedy selection in decreasing count order prevents an omitted coordinate from contributing to a shorter retained axis. Dependence across equal counts is harmless. | Selection proved in text. Sector.matrix_transfer verifies the resulting comparison |
| Clipping | Only clip the largest count if its coefficient is positive and dominates all others within the reflected piece. A nonzero row missing this coordinate precludes this specific argument. | Sector.clip_general, Sector.cut_bound |
| Inverse lattice map | The earlier displacement proof can be replaced by integer maps in both directions. Each maps into a constant enlargement. Partition the enlarged box into translates. This handles side counts of one. | Sector.enlarge, Sector.lattice_box, Sector.bridge_bounds |
| Pivot ordering | Eliminate in nondecreasing order of original supported widths. Use the largest surviving physical count as pivot. The original widths must not be recomputed from the residuals. Sorting by count produces a block upper triangular matrix with square diagonal blocks. | Written elimination and inverse-sparsity proof |
| Upper coefficient estimate | Clear positive row denominators before bounding coefficients. Nonnegativity prevents cancellation in the original coordinates. A weighted maximum forces a destination that will not be replicated. | Sector.coefficient_step, Sector.destination, Sector.matrix_narrow |
| Lower coefficient estimate | Normalize by the coefficient at the first maximum-width pivot. Its pivot column vanishes in all other residual rows. The scaled inverse transpose sends the entire small box to strictly positive multipliers. | Center construction in text. Sector.ordered_sum, Sector.inner_region, Sector.inverse_box verify the perturbation estimates |
| Negative coefficients | Reflect all negative coordinates within each sign class. The score changes only by a point-independent constant. This includes short axes. | Sector.mir_eval, Sector.largest_class |
| Several sources per destination | Each source charges at most nine times the destination count times the multiplier bound. The sum over all sources fits the common enlargement. | Sector.place_mem, Sector.win_many, Sector.many_upper |
| Signed lower shear | Use the full integer curvature widths. The signed displacement has magnitude at most one fourth of the dependent count. A doubled axis and a translate partition avoid rounding issues. | Sector.rounded, Sector.skew_mem, Sector.many_lower, Sector.broad_lower |
| Small counts | For a largest count below eight the score is bounded by the volume and a singleton suffices. | Sector.all_bounds |
| LP lift | The finite-cover theorem is combined with the earlier fixed objective result. The output includes a feasible subset attaining the maximum and comparison against every allowed competitor. | Sector.certified_regions |
| Arithmetic | Raising the continuous score to the specified least common multiple removes fractional exponents. With the domain fixed there are boundedly many constant-exponent operations on integers of linear bit length. | Written proof. No machine model for the Python code is verified |

## What the formal result assumes

The complete type of Sector.certified_regions is printed in lean/replay.log. Its explicit inputs include all of the following.

1. A nonempty finite collection of original-space direction sets with two inclusions through closed rays.
2. For each piece, a projected set and a transformed set. Sector.bridgeData requires two pairs of bounded integer transfer maps and the clipping data. Sector.transferData specifies support, coefficient bounds and proportional pullback of directions. No capacity estimate is part of those definitions.
3. Positive grid counts, admissible auxiliary widths, nonempty relative interiors and both conditions of Theorem 6. The separate matrix lemmas provide sufficient conditions.
4. The exact generator-image equivalence and the nonempty original chart relative interior.
5. Grid.Andrews for the effective dimension. Its definition is printed in the earlier audit in the same log.

The kernel audit reports only the standard logical axioms propext, Classical.choice and Quot.sound. This report does not erase any of the explicit hypotheses above. No new axiom declares the polyhedral reduction.

The remaining construction must take rational inequalities, prove a full-rank simplicial cover of their homogenized cone after rank selection, produce the ordered elimination and inverse support properties, then derive the transfer and directional data with bounds uniform over side counts. The current code has no theorem performing that construction. The finite enumeration and block triangular arguments in the paper are intended to establish it mathematically. The conversion to sorted prefixes and simplified real exponent notation is also on paper.

## Tests

This directory includes a replay of the existing 693 special-domain comparisons, 36 exact optimization instances with 5,137 candidate families, and 24 additional exact formula checks across two, three and four parameters. The last test uses powers of rational numbers, including inputs as large as 10^20. It checks the score calculation against the two closed forms. It does not enumerate the optima of those large grids.

The new finite bounds for Corollary 4 use coordinate orders chosen separately for each statement. The independent case uses the long axis first. The coupled case uses the offset first. The identification by naming the corresponding axes and the last exponent simplification are written steps. No new literature search was performed during this proof audit.
