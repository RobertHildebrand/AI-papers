# A linear determinant bound in Lean 4

Theorem 1 of *Packing objectives for integer hulls and irreducible points*.

The statement is Delta.linear_delta in LinearDelta.lean. For a full column rank
integral matrix A and integral right-hand side b, let D bound the absolute
determinants of every ordered selection of n rows. The proof gives finiteness
and the inequalities

    number of extreme points of the real convex hull of feasible lattice points
      ≤ number of feasible lattice points admitting no nonzero symmetric integral step
      ≤ ((5n + 1)/r)^n (4n)^n D / r^n,   r = 1/(2n + 2).

No boundedness hypothesis is needed. Rounding a real right-hand side, the
sharper dimension dependence, lower bounds, flatness argument, algorithms and mixed extension
are outside this verification.

## Reproduction

From this directory with elan, git and bash installed, run

    bash verify.sh

The script fetches the pinned Mathlib and its cache via Lake. For an existing
checkout with matching Mathlib commit and prebuilt dependencies, use

    MATHLIB_PACKAGES=/absolute/path/to/.lake/packages bash verify.sh

The second route was tested locally. The directory should contain mathlib and
its sibling packages. The script checks the Mathlib commit, compiles each module
into a fresh temporary directory with warnings as errors and prints the
theorem's axiom dependencies. Compare with check.log. Expect only propext,
Classical.choice and Quot.sound. No compiled project modules are distributed.

## Reading order

* Imports. Mathlib dependencies.
* Base. Matrix and volume lemmas.
* Local. Feasibility, irreducibility, normalized bases and local estimates.
* Pack. Packing and integration.
* LinearDelta. Multiplicity, finite subsets, extreme points and final theorem.
