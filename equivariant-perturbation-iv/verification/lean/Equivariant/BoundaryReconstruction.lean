import Equivariant.Separability
import Equivariant.Reflection

namespace Equivariant

/-- The canonical reconstruction from two adjacent boundary traces. -/
def fromBoundary (a b : ℝ → ℝ) (x : Point) : ℝ := a x.1 + b x.2

lemma fromBoundary_continuousOn (a b : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1)) :
    ContinuousOn (fromBoundary a b) standardTriangle := by
  apply ContinuousOn.add
  · exact ha.comp continuous_fst.continuousOn
      (fun x hx => ⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩)
  · exact hb.comp continuous_snd.continuousOn
      (fun x hx => ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩)

/-- Matching the third edge is exactly the reflected boundary equation.
The two other edges match because the opposite traces vanish at zero. -/
theorem fromBoundary_matches (a b c : ℝ → ℝ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    ((∀ t ∈ Set.Icc (0 : ℝ) 1, fromBoundary a b (t,0) = a t) ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1, fromBoundary a b (0,t) = b t) ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1, fromBoundary a b (1-t,t) = c t)) ↔
    (∀ t ∈ Set.Icc (0 : ℝ) 1, c t = a (1-t) + b t) := by
  simp only [fromBoundary, ha0, hb0, add_zero, zero_add, implies_true,
    true_and]
  constructor <;> intro h t ht <;> exact (h t ht).symm

lemma fromBoundary_canonical (a b : ℝ → ℝ) (ha0 : a 0 = 0) (hb0 : b 0 = 0) :
    CanonicalAtOrigin (fromBoundary a b) := by
  intro s t _
  simp [fromBoundary, ha0, hb0]

/-- A canonical function is uniquely determined on the triangle by its
first two boundary traces. No conditions outside the triangle are needed. -/
theorem canonical_unique (u : Point → ℝ) (a b : ℝ → ℝ)
    (hu : CanonicalAtOrigin u)
    (ha : ∀ t ∈ Set.Icc (0 : ℝ) 1, u (t,0) = a t)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, u (0,t) = b t) :
    Set.EqOn u (fromBoundary a b) standardTriangle := by
  intro x hx
  rcases x with ⟨s,t⟩
  rw [hu s t hx, ha s ⟨hx.1, by linarith [hx.2.1, hx.2.2]⟩,
    hb t ⟨hx.2.1, by linarith [hx.1, hx.2.2]⟩]
  rfl

/-- The local reconstruction has no other constraints: the third-edge
condition is sufficient for all three traces and for continuity. -/
theorem canonical_reconstruction (a b c : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hc : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t = a (1-t) + b t) :
    ∃ u : Point → ℝ, ContinuousOn u standardTriangle ∧ CanonicalAtOrigin u ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, u (t,0) = a t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, u (0,t) = b t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, u (1-t,t) = c t) := by
  exact ⟨fromBoundary a b, fromBoundary_continuousOn a b ha hb,
    fromBoundary_canonical a b ha0 hb0,
    (fromBoundary_matches a b c ha0 hb0).mpr hc⟩

/-- On each mesh rectangle the reconstructed function is affine. Hence its
restriction to either of that rectangle's refined triangles is affine.
The global assembly into the periodic triangulation is a separate step. -/
theorem fromBoundary_affine_rectangle (m : ℕ) (a b : ℝ → ℝ)
    (ha : GridAffine m a) (hb : GridAffine m b)
    (i j : ℕ) (hi : i < m) (hj : j < m) :
    ∃ α β γ : ℝ, ∀ x : Point,
      x.1 ∈ Set.Icc ((i : ℝ)/m) (((i : ℝ)+1)/m) →
      x.2 ∈ Set.Icc ((j : ℝ)/m) (((j : ℝ)+1)/m) →
      fromBoundary a b x = α*x.1 + β*x.2 + γ := by
  obtain ⟨α, c, hα⟩ := ha i hi
  obtain ⟨β, d, hβ⟩ := hb j hj
  refine ⟨α, β, c+d, ?_⟩
  intro x hx hy
  simp only [fromBoundary, hα x.1 hx, hβ x.2 hy, smul_eq_mul]
  ring

/-- Constancy on horizontal fibers is equivalent to a canonical formula
and a zero bottom trace, provided the origin value is zero. -/
theorem horizontal_fibers_iff (u : Point → ℝ) (h0 : u (0,0) = 0) :
    (∀ s t : ℝ, (s,t) ∈ standardTriangle → u (s,t) = u (0,t)) ↔
    (CanonicalAtOrigin u ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, u (s,0) = 0) := by
  constructor
  · intro h
    have hz : ∀ s ∈ Set.Icc (0 : ℝ) 1, u (s,0) = 0 := by
      intro s hs
      rw [h s 0 ⟨hs.1, le_refl 0, by simpa using hs.2⟩, h0]
    refine ⟨?_, hz⟩
    intro s t hst
    rw [h s t hst, hz s ⟨hst.1, by linarith [hst.2.1, hst.2.2]⟩, zero_add]
  · rintro ⟨ho, hz⟩ s t hst
    rw [ho s t hst, hz s ⟨hst.1, by linarith [hst.2.1, hst.2.2]⟩, zero_add]

end Equivariant
