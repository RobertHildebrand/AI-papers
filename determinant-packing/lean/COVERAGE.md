# Counting and computing integer hulls — proof coverage

The numbers below refer to main.pdf in this archive. “Full” means a proof using Lean and Mathlib. “Relative” means all steps in the specified deduction are verified given precisely stated literature inputs. “Partial” indicates that original steps remain outside Lean. “Open” indicates that this project does not yet certify the named result. The audit checks the Lean build and reported dependencies. This table records a separate comparison of statements with the manuscript.

## Literature inputs

The module Literature.lean defines propositions. No unconditional theorem asserting those propositions is part of the project. In Theorem 3 the positive real parameter κ is intended to be the volume of the Euclidean unit ball. The proofs work for any parameter satisfying the displayed hypotheses. The bibliography keys below refer to references.tex.

| Input | Content | Use |
| --- | --- | --- |
| UpperProduct | Polar finiteness and symmetric Blaschke–Santaló upper bound κ² [san] | The packing comparison for one objective |
| LowerProduct | A lower bound M on the symmetric volume product | The integrated weight supplied by one point |
| Kuperberg | LowerProduct with M = 2ⁿκ² / binom(2n,n) [kup] | Radial.kuperberg_delta |
| Mahler | LowerProduct with M = 4ⁿ / n! [mahler, preprint] | Radial.mahler_delta only |
| BodyVolume | Volume at most κD for symmetric convex bodies with full determinants bounded by D [blu, Corollary 19] | Conversion from signed hull volume to the full-minor bound |

Each determinant formula takes just one lower bound. Neither uses the other. The dimension-one proof, reflected-hull comparison, normalized-row constructions and analytic summations have no dependency on these external propositions. Mathlib provides Minkowski and Carathéodory directly.

## Numbered results

| No. | Status | Checked scope and remaining work |
| --- | --- | --- |
| 1 | Partial | Summary of multiple results. The exact weighted determinant coefficients are relative. The numerical, lower and algorithmic claims have separate gaps below. |
| 2 | Full | Delta.linear_delta gives both cardinality bounds and finiteness. Delta.round_rhs and Delta.real_delta handle rounding and the real-RHS vertex bound. |
| 3 | Relative for the two exact determinant formulas, partial overall | Radial.geometric_count uses the two product inequalities. Radial.mahler_delta and Radial.kuperberg_delta also use BodyVolume. Delta.endpoints is full. Uniform decimal simplifications remain external. |
| 4 | Partial | The exact upper coefficient is relative. Grid lemmas support the lower construction. Dilation, uniform numerical estimates and asymptotic deductions remain. |
| 5 | Partial | Arithmetic.mean26 and Arithmetic.ratio26 certify rational calculations. Realization, probability and passage to the limit remain. |
| 6 | Partial | The one-layer exposure argument is a special case of the verified deterministic rank method. Dilation, random parity selection and the index calculation remain. |
| 7 | Partial | Grid.support, Grid.tight and Grid.plane_affine check the doubled supporting plane. Grid.unimodular constructs a unique integral solution for arbitrary right-hand sides with final column +1. Global assembly, determinant estimate, integrality of the undoubled plane, distinctness and cube count remain. |
| 8 | Partial | Layers.from_binary, Layers.lift, Layers.exposure and Layers.retained_vertex give deterministic exposure on a finite retained set with compatible affine slacks. The checks, nonnegativity, candidate slack fiber uniqueness and slack data are explicit premises. Random success probabilities, simultaneous realization and lattice substitution remain. |
| 9 | Full for the binary finite bound and vertex equality, partial overall | Corners.midpoint checks the unrounded test. Binary.vertices and Binary.count give equality and the bound for groups killed by two. The general cover and order-specific estimates, lower examples and limits remain incomplete. |
| 10 | Full | Dyadic.weighted and Dyadic.full_fiber apply to every enclosing dyadic box assignment, hence to the minimal one. The latter includes summability over an infinite fiber. |
| 11 | Partial | Transfer.families and Transfer.threshold prove the aggregation and threshold estimates. Layers.no_collision and Layers.occupancy prove occupancy one under compatible modular checks. Constructing the maps, summing simplex volumes, attaining the lower bound and taking limits remain. |
| 12 | Partial | Binary.count supplies the binary corner bound. The slack condition, global reduction and normal-fan volume estimate remain. |
| 13 | Open | The exact limiting value requires the full upper transfer and a matching family. |
| 14 | Partial | Delta.projection checks the query criterion. Delta.bounded_listing verifies finite-input generation and exact vertex pruning. Recession handling, complete searches and bit bounds remain. |
| 15 | Open | Normalized bodies, polar volume bounds and packing tools are available. The small-cap construction and its count still need a proof. |
| 16 | Open | The objective list, flatness application and cap count remain. |
| 17 | Open | The conditional complexity estimate needs a formal algorithm and cost analysis. |
| 18 | Open | Simultaneous hitting and the construction of shifts remain. |
| 19 | Open | The overlap estimate for translates is distinct from Radial.supply. |
| 20 | Open | The precision argument remains. |
| 21 | Partial | The projection and finite pruning tests apply here. Derandomization, exhaustive listing and the running time remain. |
| 22 | Open | The common-direction argument, slicing induction and flatness estimate remain. |
| 23 | Partial | Lemma 24 and Theorem 25 are full. The count and volume transfers, including lower-dimensional residues, and ball asymptotics remain. |
| 24 | Full | Residue.cosets uses a convex set with a finite feasible lattice set. The rank of the real span of lattice-point differences gives the dimension. Residue.step constructs both neighbors in the contradiction argument. |
| 25 | Full | Residue.parity_max proves strict maximality against every distinct feasible same-parity point for any positive semidefinite matrix. Residue.symmetric_step proves the two-neighbor criterion for symmetric forms. |

The rational and implementation checks in checks.log supplement the formal proofs. They do not certify a theorem about the behavior of the code on arbitrary inputs. Appendix A's constructions, the complete Fourier certificate in Appendix B and the sampling analysis in Appendix C are outside the full verification claim.
