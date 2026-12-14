# Minkowski sums of cells in polyhedral subdivisions

This is a partial Lean 4 formalization of the revised paper in [the paper](../main.pdf). Start with [Coverage.md](Coverage.md) for the assumptions and gaps. The combined theorem is `ComplexData.equivalences` in [Main.lean](Minkowski/Main.lean). Minkowski/Results.lean connects the arithmetic and matrix results.

## Reproduce the checks

Install elan and Python 3.10 or newer. From this directory run

```sh
lake update
lake exe cache get
lake env python3 verify.py
```

To work interactively in the project, use `lake build` and then `lake env lean Audit.lean`. The build uses Lean 4.34.0-rc2 and Mathlib commit 85e3a25e006c35636f0e53b0e9296caca2685bc0. The recorded run used the matching local dependency cache and invoked Python with LEAN_PATH set directly. Network installation in a fresh environment was not tested.

The verification script checks that the aggregate imports and audit list agree with the source files. It copies the local Lean sources into a temporary directory, compiles them in dependency order with Lean, then checks the axiom reports. No precompiled project files are distributed. The public theorem inventory follows this project's declaration style. Private helper proofs are included transitively when used by the audited results. The recorded output is verification.txt.

An axiom audit is distinct from checking that a formal statement matches an informal theorem. In particular, geometric hypotheses appear as arguments and will never be flagged as additional axioms. Inspect the statements and their definitions before citing the coverage.
