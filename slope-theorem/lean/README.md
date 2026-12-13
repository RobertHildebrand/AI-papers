# Lean verification of the slope theorem

The Lean project checks the mathematical statements specified below. Read the exact statements and definitions in [audit.txt](audit.txt). The axiom audit checks proof dependencies. Human review of the correspondence with the intended mathematics remains important.

## Replay

From this directory with elan installed, run

~~~sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
~~~

The project pins Lean 4.34.0-rc2 and Mathlib commit 85e3a25e006c35636f0e53b0e9296caca2685bc0. The recorded replay compiled each module directly with Lean, using a prebuilt checkout of that Mathlib revision. The Lake commands are for a fresh installation with network access. No project build products are required. The three audited statements use only propext, Classical.choice and Quot.sound.

## Theorem 1

[Lattice.lean](Lattice.lean) specializes the result to real coordinate vectors and the subgroup of vectors with all coordinates integral. Feasibility means the sum of a finite list minus b is in this subgroup. Lists allow repetitions and include the empty list, so validity already excludes b in the subgroup.

[End.lean](End.lean) proves the result with any additive subgroup. The input is a locally finite cover by full-dimensional closed convex cells carrying affine formulas. This includes the maximal cells of the paper's complex. It requires neither rational data nor face-to-face intersections. The finite gradient set is the range of the linear parts. The proof pads this range to k+1 slots and proves the slots distinct. Genuine dimensionality means no nonzero direction leaves the function invariant along every line.

- [Group.lean](Group.lean) derives subadditivity and symmetry from pointwise minimality by replacement and lowering.
- [Main.lean](Main.lean) uses tight pairs and triples to handle arbitrary valid competitors. It removes the linear correction by boundedness and fixes the scale at b.
- [Geometry.lean](Geometry.lean) proves simplex rigidity using differences relative to one gradient.
- [Local.lean](Local.lean) and [Cone.lean](Cone.lean) prove local linearity. Translating into the cone produces an additive germ on a ball, which extends by integer subdivision.
- [Pieces.lean](Pieces.lean) proves the support identity and the local comparison. [Global.lean](Global.lean) propagates it across the cover by connectedness.
- [End.lean](End.lean) derives midpoint extremality from facetness.

## Theorem 2

[Extension.lean](Extension.lean) checks Slope.indecomposable_facet. Here the number of gradient slots is independent of dimension. Pieces requires each gradient to occur locally and each point and every sufficiently close point to share the closure of an open convex region with one affine formula. Exposed requires each listed gradient to be the unique maximizer in some direction.

A polytope is encoded by a finite maximum of linear forms. Indecomposable says that in any decomposition of this maximum as a sum of two such functions, the first summand is a nonnegative multiple plus a linear form. [Bounds.lean](Bounds.lean) proves the existence of a common positive scaling by induction on the number of strict inequalities, without assuming a theorem on finite generation of cones.

The formalization does not separately prove the convex-geometric dictionary relating these functional hypotheses to abstract polytopes, or the equivalence of the two definitions of genuine dimensionality. The note explains these identifications. No claims about priority or peer review follow from verification.
