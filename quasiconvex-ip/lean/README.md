# Successive lattice slices in Lean 4

Partial formalization of Lemma 4 of the quasiconvex IP draft. With elan installed, run from this directory

    lake update
    lake exe cache get
    lake env lean Slices.lean

The attached check.txt records the output of Lean with the pinned mathlib revision already built locally. The fresh download procedure was not tested. The eight axiom reports contain only propext, Classical.choice and Quot.sound.

## Scope

- split constructs the additive equivalence with the kernel times the integers from a homomorphism and a lift of 1.
- slice proves the exact covolume identity for a supplied adapted family using the adjugate of its Gram matrix. Here covol is the square root of the Gram determinant. The family starts with the unit lift, followed by the kernel vectors. The normal is given as a real linear combination of these vectors.
- width uses just the diameter parallel to the normal. A ball in the affine slice suffices.
- chain and growth prove the depth bound from a sequence of Step witnesses. The parent and child volumes must match the supplied Gram volumes at each step.
- column takes a product bound such as the LLL inequality and lower bounds of one on the column lengths. representative assumes reduced coefficients and label assumes the integer level equation.

The file does not derive Step witnesses from abstract lattices, identify Gram volume with Haar covolume, prove basis invariance, implement LLL or Hermite reduction, or formalize bit complexity or the complete optimization theorem. The separate estimates are not assembled into an executable algorithm.
