import Equivariant.TraceEquations

namespace Equivariant

/-- The common replacement operator applied to every original edge trace.
It samples at s and 1-s and uses the same two refined hats on every edge. -/
noncomputable def traceFilter (m : ℕ) (s : ℝ) : (ℝ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun f := reflectedTent m (f s) (f (1-s))
  map_add' := by intro f g; funext t; simp [reflectedTent]; ring
  map_smul' := by intro a f; funext t; simp [reflectedTent]; ring

lemma traceFilter_apply (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    traceFilter m s f t=hat m t*f s+hat m (1-t)*f (1-s) := rfl

lemma traceFilter_congr (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (f g : ℝ → ℝ) (h : Set.EqOn f g (Set.Icc 0 1)) : traceFilter m s f=traceFilter m s g := by
  funext t
  have hr : f (1-s)=g (1-s) := h ⟨by linarith [hs.2],by linarith [hs.1]⟩
  rw [traceFilter_apply,traceFilter_apply,h hs,hr]

/-- The filter commutes with either orientation of an edge. -/
lemma traceFilter_orientation (m : ℕ) (s : ℝ) (f : ℝ → ℝ) (reverse : Bool) :
    traceFilter m s (f ∘ edgeParameter reverse)=traceFilter m s f ∘ edgeParameter reverse := by
  funext t
  cases reverse <;> simp [traceFilter_apply,edgeParameter]
  ring

lemma traceFilter_regular (m : ℕ) (hm : 3 ≤ m) (s : ℝ) (f : ℝ → ℝ) :
    Continuous (traceFilter m s f) ∧ GridAffine m (traceFilter m s f) ∧
      traceFilter m s f 0=0 ∧ traceFilter m s f 1=0 := by
  exact ⟨reflectedTent_continuous m _ _,reflectedTent_gridAffine m hm _ _,
    (reflectedTent_endpoints m hm _ _).1,(reflectedTent_endpoints m hm _ _).2⟩

lemma traceFilter_samples (m : ℕ) (hm : 3 ≤ m) (s : ℝ) (f : ℝ → ℝ) :
    traceFilter m s f (1/(m:ℝ))=f s ∧ traceFilter m s f (1-1/(m:ℝ))=f (1-s) :=
  reflectedTent_samples m hm _ _

/-- Every homogeneous reflected trace row is preserved by the same
filter. No enumeration or choice of matrix coordinates is needed. -/
theorem traceFilter_preserves_row {ι : Type*} (row : TraceRow ι)
    (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) (f : ℝ → ι → ℝ)
    (hrow : ∀ t ∈ Set.Icc (0:ℝ) 1, row.evaluate f t=0) :
    ∀ t : ℝ, row.evaluate (fun t i => traceFilter m s (fun r => f r i) t) t=0 := by
  have h := equation_kernelPair (row.linearPart false) (row.linearPart true) f
    (fun t ht => by rw [←trace_row_split]; exact hrow t ht) s hs
  intro t
  have he := reflectedTent_equation (row.linearPart false) (row.linearPart true)
    (f s) (f (1-s)) h m t
  rw [trace_row_split]
  exact he

lemma traceFilter_preserves_reflected_sum (m : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (a b c : ℝ → ℝ)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, c t=a (1-t)+b t) :
    ∀ t : ℝ, traceFilter m s c t=traceFilter m s a (1-t)+traceFilter m s b t := by
  have he : Set.EqOn c ((a ∘ edgeParameter true)+b) (Set.Icc 0 1) := h
  have ht := traceFilter_congr m s hs c _ he
  rw [map_add,traceFilter_orientation] at ht
  intro t
  exact congrFun ht t

end Equivariant
