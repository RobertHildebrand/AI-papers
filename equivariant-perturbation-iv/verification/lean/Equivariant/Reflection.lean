import Mathlib

/-! The edge-reflection construction in `lem:matrix`.
No literature hypotheses are used in this module. -/
namespace Equivariant

/-- The hat at the first interior sample. This is the paper's hat,
written with the positive scale inside the absolute value. -/
def hat (m : ℕ) (t : ℝ) : ℝ := max 0 (1 - |(m : ℝ) * t - 1|)

lemma hat_continuous (m : ℕ) : Continuous (hat m) := by
  unfold hat
  fun_prop

lemma hat_zero (m : ℕ) : hat m 0 = 0 := by
  simp [hat]

lemma hat_one (m : ℕ) (hm : 3 ≤ m) : hat m 1 = 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  unfold hat
  rw [mul_one, abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

lemma hat_peak (m : ℕ) (hm : 3 ≤ m) : hat m (1 / (m : ℝ)) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  simp [hat, hm0]

lemma hat_reflected_peak (m : ℕ) (hm : 3 ≤ m) :
    hat m (1 - 1 / (m : ℝ)) = 0 := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have he : (m : ℝ) * (1 - 1 / (m : ℝ)) - 1 = m - 2 := by
    field_simp
    ring
  unfold hat
  rw [he, abs_of_nonneg (by linarith)]
  exact max_eq_left (by linarith)

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

/-- A pair in the kernel of the block matrix, expressed without choosing bases. -/
def KernelPair (A B : E →ₗ[ℝ] F) (a b : E) : Prop :=
  A a + B b = 0 ∧ B a + A b = 0

def reflectedTent (m : ℕ) (a b : E) (t : ℝ) : E :=
  hat m t • a + hat m (1-t) • b

lemma reflectedTent_equation (A B : E →ₗ[ℝ] F) (a b : E)
    (h : KernelPair A B a b) (m : ℕ) (t : ℝ) :
    A (reflectedTent m a b t) + B (reflectedTent m a b (1-t)) = 0 := by
  have ht : 1 - (1-t) = t := by ring
  simp only [reflectedTent, ht, map_add, map_smul]
  calc
    _ = hat m t • (A a + B b) + hat m (1-t) • (B a + A b) := by
      simp only [smul_add]
      abel
    _ = 0 := by rw [h.1, h.2]; simp

lemma reflectedTent_samples (m : ℕ) (hm : 3 ≤ m) (a b : E) :
    reflectedTent m a b (1 / (m : ℝ)) = a ∧
    reflectedTent m a b (1 - 1 / (m : ℝ)) = b := by
  have ht : 1 - (1 - 1 / (m : ℝ)) = 1 / (m : ℝ) := by ring
  simp only [reflectedTent, ht, hat_peak m hm, hat_reflected_peak m hm,
    one_smul, zero_smul, add_zero, zero_add, and_self]

lemma reflectedTent_endpoints (m : ℕ) (hm : 3 ≤ m) (a b : E) :
    reflectedTent m a b 0 = 0 ∧ reflectedTent m a b 1 = 0 := by
  simp [reflectedTent, hat_zero, hat_one m hm]

/-- Writing the edge equation at both reflected parameters gives a kernel pair. -/
lemma equation_kernelPair (A B : E →ₗ[ℝ] F) (f : ℝ → E)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, A (f t) + B (f (1-t)) = 0)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    KernelPair A B (f t) (f (1-t)) := by
  refine ⟨h t ht, ?_⟩
  have hr := h (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have he : 1 - (1-t) = t := by ring
  rw [he, add_comm] at hr
  exact hr


/-- Affine on every closed subinterval of the uniform mesh. -/
def GridAffine (m : ℕ) (f : ℝ → E) : Prop :=
  ∀ i : ℕ, i < m → ∃ c d : E,
    ∀ t ∈ Set.Icc ((i : ℝ) / m) (((i : ℝ) + 1) / m), f t = t • c + d

lemma hat_gridAffine (m : ℕ) (hm : 3 ≤ m) : GridAffine m (hat m) := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < m := by linarith
  intro i hi
  by_cases hi0 : i = 0
  · subst i
    refine ⟨(m : ℝ), 0, ?_⟩
    intro t ht
    have ht0 : 0 ≤ t := by simpa using ht.1
    have ht1 : t ≤ 1 / (m : ℝ) := by simpa using ht.2
    have hu : (m : ℝ) * t ≤ 1 := by nlinarith [(le_div_iff₀ hpos).mp ht1]
    have hl : 0 ≤ (m : ℝ) * t := mul_nonneg (le_of_lt hpos) ht0
    unfold hat
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    simp only [smul_eq_mul]
    ring
  by_cases hi1 : i = 1
  · subst i
    refine ⟨-(m : ℝ), 2, ?_⟩
    intro t ht
    have hl : 1 ≤ (m : ℝ) * t := by
      have := (div_le_iff₀ hpos).mp ht.1
      norm_num at this
      nlinarith
    have hu : (m : ℝ) * t ≤ 2 := by
      have := (le_div_iff₀ hpos).mp ht.2
      norm_num at this
      nlinarith
    unfold hat
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    simp only [smul_eq_mul]
    ring
  · refine ⟨0, 0, ?_⟩
    intro t ht
    have hi2 : 2 ≤ i := by omega
    have hi2' : (2 : ℝ) ≤ i := by exact_mod_cast hi2
    have hl : (i : ℝ) ≤ t * m := (div_le_iff₀ hpos).mp ht.1
    unfold hat
    rw [abs_of_nonneg (by nlinarith), max_eq_left (by nlinarith)]
    simp

lemma GridAffine.reflect {m : ℕ} (hm : 0 < m) {f : ℝ → E}
    (hf : GridAffine m f) : GridAffine m (fun t => f (1-t)) := by
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  intro i hi
  have hj : m - 1 - i < m := by omega
  obtain ⟨c, d, hcd⟩ := hf (m - 1 - i) hj
  refine ⟨-c, c + d, ?_⟩
  intro t ht
  have he : ((m - 1 - i : ℕ) : ℝ) = m - 1 - i := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hmem : 1-t ∈ Set.Icc (((m - 1 - i : ℕ) : ℝ) / m)
      ((((m - 1 - i : ℕ) : ℝ) + 1) / m) := by
    rw [he]
    constructor
    · apply (div_le_iff₀ hpos).mpr
      have := (le_div_iff₀ hpos).mp ht.2
      nlinarith
    · apply (le_div_iff₀ hpos).mpr
      have := (div_le_iff₀ hpos).mp ht.1
      nlinarith
  change f (1-t) = t • -c + (c+d)
  rw [hcd (1-t) hmem, sub_smul, one_smul, smul_neg]
  abel

lemma reflectedTent_gridAffine (m : ℕ) (hm : 3 ≤ m) (a b : E) :
    GridAffine m (reflectedTent m a b) := by
  intro i hi
  obtain ⟨c, d, hcd⟩ := hat_gridAffine m hm i hi
  obtain ⟨e, g, heg⟩ := (hat_gridAffine m hm).reflect (by omega) i hi
  refine ⟨c • a + e • b, d • a + g • b, ?_⟩
  intro t ht
  simp only [reflectedTent, hcd t ht, heg t ht, smul_eq_mul,
    add_smul, mul_smul, smul_add]
  abel

lemma reflectedTent_continuous [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (m : ℕ) (a b : E) :
    Continuous (reflectedTent m a b) := by
  exact ((hat_continuous m).smul continuous_const).add
    (((hat_continuous m).comp (continuous_const.sub continuous_id)).smul continuous_const)

/-- The full constructive conclusion of the reflection lemma. -/
theorem reflection_witness [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] (A B : E →ₗ[ℝ] F) (a b : E)
    (h : KernelPair A B a b) (hne : a ≠ 0 ∨ b ≠ 0)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ f : ℝ → E, Continuous f ∧ GridAffine m f ∧ f 0 = 0 ∧ f 1 = 0 ∧
      (∀ t : ℝ, A (f t) + B (f (1-t)) = 0) ∧
      (f (1 / (m : ℝ)) ≠ 0 ∨ f (1 - 1 / (m : ℝ)) ≠ 0) := by
  refine ⟨reflectedTent m a b, reflectedTent_continuous m a b,
    reflectedTent_gridAffine m hm a b, (reflectedTent_endpoints m hm a b).1,
    (reflectedTent_endpoints m hm a b).2, reflectedTent_equation A B a b h m, ?_⟩
  simpa only [(reflectedTent_samples m hm a b).1,
    (reflectedTent_samples m hm a b).2] using hne


/-- A nonzero solution on the interval exists exactly when a nonzero
block-kernel pair exists. No continuity assumption is needed here. -/
theorem edge_solution_iff_kernelPair (A B : E →ₗ[ℝ] F) :
    (∃ f : ℝ → E,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, A (f t) + B (f (1-t)) = 0) ∧
      ∃ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0) ↔
    ∃ a b : E, KernelPair A B a b ∧ (a ≠ 0 ∨ b ≠ 0) := by
  constructor
  · rintro ⟨f, hf, t, ht, hne⟩
    exact ⟨f t, f (1-t), equation_kernelPair A B f hf t ht, Or.inl hne⟩
  · rintro ⟨a, b, hab, hne⟩
    refine ⟨reflectedTent 3 a b, fun t _ => reflectedTent_equation A B a b hab 3 t, ?_⟩
    rcases hne with ha | hb
    · refine ⟨1 / 3, by norm_num, ?_⟩
      have hs : reflectedTent 3 a b (1 / 3) = a :=
        (reflectedTent_samples 3 (by omega) a b).1
      rw [hs]
      exact ha
    · refine ⟨1 - 1 / 3, by norm_num, ?_⟩
      have hs : reflectedTent 3 a b (1 - 1 / 3) = b :=
        (reflectedTent_samples 3 (by omega) a b).2
      rw [hs]
      exact hb

end Equivariant
