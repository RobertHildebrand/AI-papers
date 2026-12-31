import Equivariant.FilteredUniqueness

namespace Equivariant

lemma canonical_origin_mul_iff (c : ℝ) (hc : c ≠ 0) (u : Point → ℝ) :
    CanonicalAtOrigin (fun x => c*u x) ↔ CanonicalAtOrigin u := by
  constructor <;> intro h a b hab
  · have he := h a b hab
    dsimp at he
    exact mul_left_cancel₀ hc (by nlinarith [he])
  · dsimp
    rw [h a b hab]
    ring

lemma canonical_right_mul_iff (c : ℝ) (hc : c ≠ 0) (u : Point → ℝ) :
    CanonicalAtRight (fun x => c*u x) ↔ CanonicalAtRight u := by
  constructor <;> intro h a b hab
  · have he := h a b hab
    dsimp at he
    exact mul_left_cancel₀ hc (by nlinarith [he])
  · dsimp
    rw [h a b hab]
    ring

lemma canonical_top_mul_iff (c : ℝ) (hc : c ≠ 0) (u : Point → ℝ) :
    CanonicalAtTop (fun x => c*u x) ↔ CanonicalAtTop u := by
  constructor <;> intro h a b hab
  · have he := h a b hab
    dsimp at he
    exact mul_left_cancel₀ hc (by nlinarith [he])
  · dsimp
    rw [h a b hab]
    ring

lemma PreservesCanonical.mul {u v : Point → ℝ} (h : PreservesCanonical u v)
    (c : ℝ) (hc : c ≠ 0) : PreservesCanonical (fun x => c*u x) (fun x => c*v x) :=
  ⟨fun ho => (canonical_origin_mul_iff c hc v).mpr (h.1 ((canonical_origin_mul_iff c hc u).mp ho)),
   fun hr => (canonical_right_mul_iff c hc v).mpr (h.2.1 ((canonical_right_mul_iff c hc u).mp hr)),
   fun ht => (canonical_top_mul_iff c hc v).mpr (h.2.2 ((canonical_top_mul_iff c hc u).mp ht))⟩

lemma FilteredBoundary.mul {m : ℕ} {s : ℝ} {u v : Point → ℝ}
    (h : FilteredBoundary m s u v) (c : ℝ) :
    FilteredBoundary m s (fun x => c*u x) (fun x => c*v x) := by
  intro side t ht
  have he := h side t ht
  cases side <;> dsimp [boundaryTrace] at * <;>
    rw [traceFilter_apply] at * <;> rw [he] <;> ring

/-- Signed transport of profiles commutes with the reconstructed values.
This applies in particular to the minus sign in reflection relations. -/
theorem filtered_canonical_mul {m : ℕ} {s : ℝ} {u v w : Point → ℝ}
    (c : ℝ) (hc : c ≠ 0) (hu : HasCanonicalVertex u)
    (hv : FilteredBoundary m s u v) (pv : PreservesCanonical u v)
    (hw : FilteredBoundary m s (fun x => c*u x) w)
    (pw : PreservesCanonical (fun x => c*u x) w) :
    Set.EqOn w (fun x => c*v x) standardTriangle := by
  have hcu : HasCanonicalVertex (fun x => c*u x) := by
    rcases hu with h | h | h
    · exact Or.inl ((canonical_origin_mul_iff c hc u).mpr h)
    · exact Or.inr (Or.inl ((canonical_right_mul_iff c hc u).mpr h))
    · exact Or.inr (Or.inr ((canonical_top_mul_iff c hc u).mpr h))
  exact filtered_canonical_unique hcu hw (hv.mul c) pw (pv.mul c hc)

end Equivariant
