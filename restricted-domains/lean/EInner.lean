import EBand
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J]

theorem ordered_sum (V : J → ℝ) (hv : ∀ i, 0 < V i) (B a : ℝ) (hb : 0 ≤ B) (ha : 0 ≤ a)
    (x : J → ℝ) (hx : ∀ i, |x i| ≤ a*V i) (L : J → J → ℝ)
    (hl : ∀ h i, |L h i| ≤ B ∧ (L h i ≠ 0 → V h ≤ V i)) (i : J) :
    |∑ h, L h i*x h| ≤ (Fintype.card J:ℝ)*B*a*V i := by
  have bd (h : J) (_ : h ∈ univ) : |L h i*x h| ≤ B*(a*V i) := by
    by_cases ne : L h i = 0
    · rw [ne,zero_mul,abs_zero];exact mul_nonneg hb (mul_nonneg ha (hv i).le)
    rw [abs_mul]
    exact mul_le_mul (hl h i).1 ((hx h).trans
      (mul_le_mul_of_nonneg_left ((hl h i).2 ne) ha)) (abs_nonneg _) hb
  apply ((abs_sum_le_sum_abs _ _).trans (sum_le_sum bd)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem inner_region (V : J → ℝ) (hv : ∀ i, 0 < V i)
    (B a : ℝ) (hb : 0 ≤ B) (ha : 0 ≤ a) (small : (Fintype.card J:ℝ)*B*a < 1)
    (R : J → J → ℝ) (hr : ∀ h i, |R h i| ≤ B ∧ (R h i ≠ 0 → V h ≤ V i))
    (s t : J → ℝ) (center : ∀ i, ∑ h, R h i*s h = V i)
    (close : ∀ i, |t i - s i| ≤ a * V i) :
    ∀ i, 0 < ∑ h, R h i*t h := by
  intro i
  have he := ordered_sum V hv B a hb ha (fun h => t h-s h) close R hr i
  simp only [mul_sub,sum_sub_distrib,center] at he
  linarith [(abs_le.mp he).1,mul_lt_mul_of_pos_right small (hv i)]

variable {I : Type} [Fintype I]
theorem inverse_box (U : Set (Option I → ℝ)) (W : I → ℕ) (N F : ℕ) (hf : 0 < F)
    (V : Option I → ℝ) (hv : ∀ i, 0 < V i) (eq : ∀ i, V (some i) = (N:ℝ)/W i)
    (B : ℝ) (hb : 0 ≤ B) (small : (Fintype.card (Option I):ℝ)*B*(2/F) < 1)
    (R : Option I → Option I → ℝ)
    (hr : ∀ h i, |R h i| ≤ B ∧ (R h i ≠ 0 → V h ≤ V i))
    (s : Option I → ℝ) (ha : s none = 1)
    (center : ∀ i, ∑ h, R h i*s h = V i)
    (bound : ∀ i, |s (some i)| ≤ F*V (some i))
    (cone : ∀ t, (∀ i, 0 < ∑ h, R h i*t h) → t ∈ closure (rays U)) :
    broad U W N F := by
  refine ⟨fun i => s (some i),fun i => by simpa only [eq] using bound i,?_⟩
  intro t et close
  apply cone
  apply inner_region V hv B (2/F) hb (by positivity) small R hr s t center
  intro i
  cases i with
  | none => rw [ha,et,sub_self,abs_zero];exact mul_nonneg (by positivity) (hv _).le
  | some i =>
    rw [eq,div_mul_eq_mul_div]
    exact close i
end Sector
