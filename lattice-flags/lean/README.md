# A polar proof of Andrews' bound — partial Lean 4 formalization

The source checks a conditional reduction, not the assertion for all lattice polytopes.
The [companion note](../andrews-linear.pdf) gives the mathematical argument. The formalization uses
ordinary unweighted AM–GM at the global step instead of Jensen.

## Replay
With elan and git installed, from this directory run

    lake update
    lake exe cache get
    lake env lean Andrews.lean

Lean 4.34.0-rc2 and the mathlib revision are pinned. The recorded check used the existing
compiled mathlib checkout at that revision via LEAN_PATH. No fresh dependency download was tested.
The final four axiom reports in audit.txt should contain only propext, Classical.choice and Quot.sound.

## Reading the theorems

* Andrews.Data uses V for vertices and F for facets. choose v selects d distinct facets
  with nonsingular integer normal matrix. capacity bounds the number of selections of a
  facet by d times its lattice-normalized area.
* Andrews.capacity_of_cover verifies capacity from a finite cover by simplices of at most d
  vertices and a bound on the number of simplices by normalized area.
* Andrews.Data.a uses only the selected heights divided by d. Thus primal proves an
  inequality rather than the equal-share identity of the paper. Data.paired uses the
  nonzero integer determinant and AM–GM. Data.b is the determinant divided by the product
  of the chosen support heights.
* Andrews.aggregate multiplies the local bounds and applies AM–GM to both products.
  Data.polar gives m^(d+1) ≤ U^d B assuming the primal decomposition and the polar packing.
* Data.winner and Data.fromCells prove containment and disjointness of open simplices and
  derive packing by measure additivity. The coordinates p are translated vertices, y the
  scaled facet normals. The proof assumes their incidence and separation relations.
  With a product estimate U B ≤ C² it proves m^(d+1) ≤ C² U^(d−1).
  Andrews.extract takes roots and gives the real exponents.

## Unformalized inputs

Construct the data from an arbitrary full-dimensional lattice polytope. Supply independent
active normals, the facet triangulations and unit-volume estimates, the normalized pyramid
decomposition, polar incidence and strict separation, measurability and the determinant
volume formula for each open simplex. Instantiate the measure by d! times Lebesgue measure.
Establish the existence of a suitable center using Blaschke–Santaló with C = d! times
the Euclidean unit ball volume. The numerical 2π/e simplification and the weighted
extension in the note are also outside this formalization.
