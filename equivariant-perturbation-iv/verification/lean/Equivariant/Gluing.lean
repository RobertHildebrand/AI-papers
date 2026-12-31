import Mathlib

/-! The topological assembly step, separated from the combinatorics of the
particular triangulation. All cover and compatibility obligations are explicit. -/
namespace Equivariant

/-- Compatible continuous functions on a locally finite closed cover glue
uniquely. The use of choice selects a piece, but agreement makes the result
independent of that selection. -/
theorem continuous_gluing {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : ι → Set X) (f : ι → X → Y)
    (hcover : ∀ x : X, ∃ i, x ∈ K i) (hclosed : ∀ i, IsClosed (K i))
    (hloc : LocallyFinite K) (hcont : ∀ i, ContinuousOn (f i) (K i))
    (hagree : ∀ i j x, x ∈ K i → x ∈ K j → f i x = f j x) :
    ∃ g : X → Y, Continuous g ∧ (∀ i, Set.EqOn g (f i) (K i)) ∧
      ∀ h : X → Y, (∀ i, Set.EqOn h (f i) (K i)) → h = g := by
  classical
  let g : X → Y := fun x => f (Classical.choose (hcover x)) x
  have hg : ∀ i, Set.EqOn g (f i) (K i) := by
    intro i x hx
    exact hagree _ i x (Classical.choose_spec (hcover x)) hx
  have hcov : (⋃ i, K i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hcover x
  refine ⟨g, hloc.continuous hcov hclosed (fun i => (hcont i).congr (hg i)), hg, ?_⟩
  intro h hh
  funext x
  obtain ⟨i,hi⟩ := hcover x
  exact (hh i hi).trans (hg i hi).symm

/-- A glued function inherits a symmetry whenever pieces carry that symmetry
and the chosen index map takes each piece into its paired piece. -/
theorem gluing_inherits_symmetry {X Y ι : Type*}
    (K : ι → Set X) (f : ι → X → Y) (g : X → Y)
    (hcover : ∀ x : X, ∃ i, x ∈ K i)
    (hglue : ∀ i, Set.EqOn g (f i) (K i))
    (T : X → X) (S : Y → Y) (index : ι → ι)
    (hmap : ∀ i, Set.MapsTo T (K i) (K (index i)))
    (hequiv : ∀ i x, x ∈ K i → f (index i) (T x) = S (f i x)) :
    ∀ x : X, g (T x) = S (g x) := by
  intro x
  obtain ⟨i,hi⟩ := hcover x
  rw [hglue (index i) (hmap i hi), hequiv i x hi, hglue i hi]

end Equivariant
