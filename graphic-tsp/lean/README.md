# Verified graphic TSP inequalities

Research question and direction by Robert Hildebrand. OpenAI Codex wrote the research note and developed the proposed proofs. Theorems 1, 1A and 6 in [the paper](../main.pdf) have Lean proofs. The scope is the unit-cost graphic TSP on finite connected simple graphs. These proofs concern the quality of a tour relative to an LP lower bound. They do not analyze the running time of an implementation.

## Start with the statements

All theorem names here are in TSP.MathlibInterface. With n vertices, write L for the ordinary cut LP optimum and t for the minimum size of a connected spanning Eulerian multigraph. See TSP/MathlibInterface/Definitions.lean for the definitions. Their source agrees with the GST archive after removal of import lines, as documented in definition-check.log.

| File | Theorem | Result |
| --- | --- | --- |
| TSP/GraphicBound.lean | graphic_bound | 72629 t ≤ 100643 L − 56547 for n ≥ 3. The saving for n = 2 is 56028. The ratio is strictly below 100643/72629, which is strictly below 14524/10481. |
| TSP/Epsilon.lean | epsilon_bound | The four-term upper bound in Theorem 1A under L ≥ (1+ε)n, ε ≥ 0, n ≥ 3. |
| TSP/Epsilon.lean | rank_excess_bound, large_excess_bound | Rows (R) and (S) of Section 11.1, including their additive terms. |
| TSP/BalancedExcess.lean | balanced_tour | A tour satisfying row (T) of Section 11.1. |
| TSP/Epsilon.lean | excess_four_thirds, relative_gst_saving | The fourth term’s 4/3 threshold and the relative reductions on page 1. |
| Improvement.lean | improved_tour_of_cut_weights | A tour within the improved coefficient for every feasible cut vector, including the singleton case. |
| RefineBound.lean | weighted_graphic_bound | For n ≥ 3 and every optimal extreme vector x, 38759526679 t ≤ 53709604756 L − 30177094554 − 1461504 (L − n) + 346173 Z(x). |
| RefineBound.lean | separated_graphic_bound | When every positive entry of x is at least 1/20000, the ratio is strictly below 53709604756/38759526679. |
| Improvement.lean | weighted_certificate | An optimal extreme point exists and gives the minimum of the two affine upper bounds. |
| Improvement.lean | strict_general_improvement, block_comparison, weighted_comparison, cutoff_checks | Exact comparisons including the additive constants, and illustrative bounds after rounding down. |

Z(x) sums max(1 − 20000 x(e), 0) over positive entries only. The weighted formula applies without a minimum entry assumption. Its leading coefficient alone is not an unconditional guarantee. The exact test in weighted_comparison is preferable to comparing decimal approximations.

## Read the proofs

The [uniform theorem](TSP/GraphicBound.lean), [weighted theorem](RefineBound.lean), [comparisons](Improvement.lean) and [source and target estimates](TSP/BoxProof.lean) are available directly. See the [audit and replay output](epsilon.log) for their printed statements.

[RankCost](TSP/RankCost.lean) adapts the GST pair aggregation before applying the rank estimate. [RankBlocks](TSP/RankBlocks.lean) and [ExcessGlue](TSP/ExcessGlue.lean) give row (R). [RootCosts](TSP/RootCosts.lean) proves the separate block estimate for row (S). The elementary comparison with GST equation (57) and the standard spanning-tree argument are given on paper. The rational checks also reproduce the crossover values and all entries of the comparison table.

## Reproduction

The checkout contains the extensions and a compact record of changes to the [pinned GST archive](https://github.com/Mehrdad-Sohrabi/Graphic-TSP/blob/8325d4d9be5b799b273e103fe1d9187e84d3b464/GraphicTSP_Mathlib_Proofs.zip). Run the following commands from this directory. The first command restores 1,260 upstream files from the authors' ZIP and verifies every source against the 1,380 SHA-256 entries in [manifest.tsv](manifest.tsv). To use an already downloaded copy, run `python3 restore.py /path/to/GraphicTSP_Mathlib_Proofs.zip` for this step. The restoration stops if an edited file would be overwritten.


Use elan and Git with Python 3.10 or later, assertions enabled. The toolchain is Lean 4.34.0-rc2. The pinned Mathlib revision in lakefile.toml is 85e3a25e006c35636f0e53b0e9296caca2685bc0. From the lean directory run

~~~sh
python3 restore.py
lake update
lake exe cache get
lake env python3 verify.py
~~~

The verifier checks the SHA-256 digests of the Lean files, checks the dependency closure, runs a separate rational arithmetic test, compiles all modules into a new temporary directory, runs AuditImprovement.lean, and invokes ReplayImprovement.lean on top of the external imports. Set RANK_JOBS for parallelism. The default is four. The numerical test can also be run on its own with python3 check_constants.py. Rebuild the paper from the parent directory with `latexmk -pdf main.tex`.

## Verification record

The recorded run used fresh compilations of the project sources and the existing external Lean and Mathlib installation. The verification was done in stages. The bundled verifier combines the stages. The external dependencies were not rebuilt from source.

1. The earlier distributed VerifiedTSP.zip had SHA-256 digest 6585cb18f2c186ee5020f2be2a2398c323e4cf09847c986ac6fdf4ce22d31d7a. Its extracted Lean files matched their manifest and the working copies. The original verifier built the 1,362 TSP modules and AuditBound in a temporary directory, replayed the original project, then checked WeightedPairs.lean. See rebuild.log. The expanded audit and replay scripts are included here.
2. The expanded run used only those freshly compiled TSP objects plus the external dependencies. WeightedPairs and the six new modules were compiled, then the expanded audit and kernel replay were run. See extension.log. The expanded results supersede the earlier partial verification of Theorem 6.
3. AuditImprovement checks project axioms and prints the public declarations. Its axiom collection allows only propext, Classical.choice, and Quot.sound. ReplayImprovement checks the project again against the external imports with Lean.Replay. The only two declarations skipped are compiler-generated run._unsafe_rec workers for AdaptiveDFS and GreedySearch. The audit checks that ordinary declarations mention neither worker. Neither check constitutes independent human review of the exposition.

4. For Theorem 1A we compiled nine additional modules against the existing Lean objects for the preceding project. All earlier source files matched the prior manifest before we updated the two audit scripts. We reran the expanded axiom check and kernel replay on the combined project. See [epsilon.log](epsilon.log). The independent restoration test reconstructed all 1,380 Lean files and checked their digests and dependency coverage.
