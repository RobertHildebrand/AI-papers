# Mathematical and computational audit

This audit is a second pass by the same AI assistant. The two arithmetic proofs use different variables, partitions and checking programs. Neither constitutes independent human review or a proof-assistant formalization.

## Proof dependencies

1. The singleton cap needs a nonnegative load and a concave, nondecreasing response normalized to zero. The large coefficient meets its singleton contact. Subadditivity alone would not pay for each additional large item because its coefficient subtracts the intercept. The required inequality follows from the derivative at the added item's own load, bounded by the anchor derivative.
2. The ratio M(s)/s is initially constant. If the positive marginals sum to exactly one there may be a whole interval of separating thresholds. Zero suffices in that case. Strict concavity is only used for contacts and the corresponding complexity statement. Zero-attraction items are projected out for those statements.
3. At a positive threshold every supporting set must be a singleton large item or an exact small-item fill. The scaled residual vector need not be in the unit box. This is precisely why the exactness criterion requires convex-hull membership. One may not allocate the high-item masses first and round the residual vector as if it were always feasible.
4. The single-row proof uses a slice of the full cube. Including the budget equality can introduce another fractional coordinate. The 0.883704 guarantee therefore concerns the unrestricted concave closure. The one-fractional-coordinate reduction includes a pivot strictly larger than the anchor. Omitting this possibility gives an incorrect stronger constant.
5. The exact logit bound is an infimum of a three-parameter expression. The numerical interval is rigorous subject to checking finite exact calculations. The closer endpoints are not claimed to be a closed form. independent.py uses a stationary point search only to find a rational witness. The lower proof checks nonnegative transformed coefficients on three load domains without assuming any stationary point is globally optimal.
6. The many-row result is a tight uniform limit. For fixed support size the earlier weighted threshold result gives a better guarantee. The example taking all k-subsets uses unbounded support as k increases.
7. The adaptive search may always stop refinement early. Each surviving price vector is a valid majorant. The suffix test is applied to the last full majorant with its own intercept, separately from the inherited minimum. Forcing an inclusion triggers a restart. Suppressing a small set of exclusions can waste work but never removes a feasible solution.
8. For balanced data the identity uses equal weighted totals, not equal unweighted means. The stored fractional point only tests numerical near-attainment. The common tangent at one gives the stated corrected bound using the k largest totals even if exact equality fails.

## Literature assessment

The primary candidate contribution is the exact two-item reduction for the dependence-optimized single-row distribution and the sharp logit ratio. A search failure cannot establish priority. Searches covered logit maximum capture, concave closures, budget-additive functions, weighted threshold potentials, sum-of-ratios formulations and concave-over-modular maximization. Important overlapping work includes

- [Si Salem et al., Section 5.2](https://arxiv.org/abs/2309.04339). Equation (9) gives the finite threshold relaxation, and Lemma 1 supplies the rounding guarantee. The integral representation of the present bound explains the connection.
- [Barman, Fawzi and Fermé](https://doi.org/10.4230/LIPIcs.STACS.2021.9). Count-based concave coverage and a Poisson ratio. The dependence-optimized closure for arbitrary real item weights has a different denominator and feasible distributions.
- [Ljubić and Moreno](https://doi.org/10.1016/j.ejor.2017.09.023) and [Méndez-Vogel et al.](https://doi.org/10.1016/j.omega.2025.103339). Earlier outer approximation, submodular cuts and row generation. Public previews limited parts of this comparison.
- [Altekin et al.](https://doi.org/10.1007/s11590-020-01684-y). Linear and conic models. The experiments do not cover all these alternative implementations.
- [Freire, Moreno and Yushimito](https://pure.uai.cl/en/publications/a-branch-and-bound-algorithm-for-the-maximum-capture-problem-with/). Prior greedy relaxation and branch-and-bound for capture.

## Reproducibility limitations

The independent arithmetic verification concerns the approximation constant. Solver status checks compare selected sets with other feasible solutions. They cannot validate floating-point pruning on every unvisited node. One Gurobi termination conflicts with a feasible set in the original grid and remains flagged. Do not pool mutually completed time ratios with timeout counts. The 18 large cases are a small synthetic stress test with three timing repetitions, not 54 independently sampled instances. The large comparison has separate missing rows for license-limited models. The balanced heuristic was developed after inspecting those cases. Fresh instances and a disinterested proof review are still needed before submission.
