# Lot streaming in a 1+m hybrid flow shop

Robert Hildebrand · OpenAI Codex · Preprint · December 17, 2026 · Independent review pending

The paper is [main.pdf](main.pdf). Section 9 maps the mathematical results to Lean. Novelty.md discusses the closest literature and the scope of the search.

## Replay

Use the pinned Lean version and Mathlib revision in lean-toolchain and lakefile.toml. From the [lean](lean/) directory, run

    lake update
    lake exe cache get
    lake env sh verify.sh >verification-new.txt 2>&1
    tail verification-new.txt

Alternatively provide LEAN_PATH for the compiled Mathlib dependencies and run sh verify.sh. The recorded replay used this route. The script checks each source in dependency order in a fresh temporary directory, promotes warnings to errors and ends with REPLAY PASSED on success. For the Lean Std subset alone, run sh verify.sh core. The subset covers the search, update bound, 180 benchmark certificates and elementary anchor arithmetic. The complete reductions require Mathlib.

Audit.lean imports every proof module and reports all 335 named theorems. The full replay is verification.txt. The counts include 180 benchmark theorems and many supporting lemmas. They are not a count of independent research contributions. The bare 16 printed in Search is the excess over 50 for the sample. No external compiler trust via native_decide is used.

## What the formal proof establishes

* Reduction.two and Reduction.three in Physical.lean are the top-level decision equivalences for the two source problems. Physical uses a finite set of pieces, positive real sizes, exact unit volumes, a permutation of first-stage ranks, no idle first-stage time, explicit second-stage start times and disjunctive nonoverlap. First-stage idle can always be removed by moving production earlier. Allowed is a predicate accepting size one. Instantiate it with True or with membership in positive integral sizes. The proofs derive absence of splitting and give both directions. Reduction.outputBound bounds magnitudes when each source number is at most twice the target sum.
* ContinuousLot.fixed, optimum, uncapped, allSlots and allConvex are in RealShop, Best, Bounds and AllSlots. Machine loads are lists. Reordering can select any machine. The paper gives the scheduling interpretation. ContinuousLot.make constructs the coefficients for any positive p and any positive machine count.
* FloorReal.strictGap, deadline and minimum use arbitrary real processing times. Bridge.gapBoth connects the integer search to the real recurrence for positive rational data. Sharp.family uses p=1. Lot.accelerated proves minimality on the shortened interval and bounds total slot updates. Complexity refers to the running-sum queue implementation. The executable Lean reference recomputes sums and uses lists.
* Products.faster and Products.upper prove the two transformations in the multi-product sandwich. Examples.lean checks both example families by case analysis over products and machine assignments, up to first-machine symmetry, using exact real linear arithmetic. Stage-one time rules out counts above four.
* The known NP-hardness of the two source languages and the standard arithmetic bit-cost argument remain external. There is no formal theory of Turing reductions here. The proof files do not certify the Python implementation, Gurobi, the figures, reported runtimes or claims about other publications. Read Section 9 for scope.

## Reproducing the experiments

From the paper directory, use Python 3.10 or later. Run python3 check.py first to check 567 small cases and generate grid.csv. Run python3 certify.py to create uncapped.csv and regenerate lean/Grid.lean. Search.test checks each proposed deadline and its predecessor inside Lean. The test grid uses m-1 as machine parameter and scaled excess over DU as time. The optional corrected tail_model_gurobi.py requires a separate Gurobi installation and license. Its driver now enforces the comparison cap U//2.

Run `python3 report.py` to summarize the archived results. To repeat the timings, run `python3 mipbench.py` (SciPy 1.17.1, HiGHS 1.12.0), then `python3 bench.py`, then `python3 report.py`. These commands overwrite mip.csv and times.csv. Status 0 indicates optimality and 1 indicates the solver limit. Empty cells mean no value was returned. Times in mip.csv are seconds. Times in times.csv are microseconds per call, with J for joint and S for separate searches.

Run python3 continuous.py for the continuous comparisons. Run python3 examples.py with SciPy installed for independent rational primal and dual checks of all feasible patterns in the counterexamples. The Lean proofs in Examples.lean require neither SciPy nor the Python results.

To build the paper, run pdflatex main.tex three times. Both required figures are included.

## Mixed-integer models

Section 7.2 gives Model A (completion times), Model B (tail loads with quantity bounds) and Model C (size choices without big-M). Run `python3 models.py` with SciPy installed to compare all three with exhaustive enumeration on 567 small instances. Only Model B was timed on the 90 published instances. Its archived implementation in mipbench.py omits the optional strengthening z >= x. The Gurobi driver uses the same tail inequalities with explicit sums and a warm start.
