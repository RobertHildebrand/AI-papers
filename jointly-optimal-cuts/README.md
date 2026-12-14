# Jointly optimal cutting planes for group problems

**Robert Hildebrand and Yuan Zhou** · December 2026 working draft

[Paper](main.pdf) · [LaTeX](main.tex) · [Additional results and research directions](jointly-optimal-cuts-additional-results.tex) · [Lean verification guide](verification/lean/README.txt) · [Computations and exact data](computations.zip)

**AI disclosure.** Yuan Zhou and Robert Hildebrand conceived this paper and provided the early results. ChatGPT Astra 6.2 and 6.3 completed many of the new results.

How much volume can several cuts remove together? For cyclic groups of prime order, the draft identifies the best pairs, triples and quadruples. At order 11, the fourth cut uses multiplier 5 even though multiplier 4 removes more volume on its own.

## Verification scope

Lean verification is partial. The build audits 347 declarations. Under the group conditions, Lean checks all budgets at order 7 and the single-cut and pair optima at order 11. For primes at least 61 it proves that the second cut adds more than 70% of the first cut’s volume. The [general pair argument](verification/lean/LargePair.lean) still assumes an upper bound on extreme cuts outside that pair. The [audit](verification/lean/Audit.lean) records dependencies. The October companion retains its own qualifications.

## Reproduction

Run these commands from this directory with Lean's Elan toolchain manager, Python 3 and a LaTeX installation available.

```sh
latexmk -pdf main.tex
(cd verification/lean && lake exe cache get && lake build)
unzip computations.zip
python3 -B -S computations/replay_optimality.py
python3 -B -m unittest discover -s computations -p 'test_*.py' -v
```

The archive contains the computations and results directories. The Python replay runs separately from the Lean proofs.
