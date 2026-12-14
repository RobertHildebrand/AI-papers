import TSP.BoxRows
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

def Strong (s g H : ℝ) : Prop :=
  35/4 + 141*g ≤ H ∧ 86/5 -52*s+141*g ≤ H
def High (s g H : ℝ) : Prop :=
  9/100 ≤ g ∧ 22-50*s ≤ H ∧ 141*g ≤ H
def Reserve (s g q H : ℝ) : Prop :=
  (Strong s g H ∨ High s g H) ∧ (q ≤ 9/100 → 30-50*s ≤ H)

theorem Reserve.broad {s g q H : ℝ} (h : Reserve s g q H) (hg : 0 ≤ g)
    (hsg : s+g ≤ 161/500) : 27/2-30*s ≤ H ∧ 141*g ≤ H := by
  rcases h.1 with ⟨h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩ <;> constructor <;> linarith

theorem ramp_count {r : ℕ} {a N y c μ R : ℝ} (h : RampBound r a N y c μ R)
    (hμ : 0 ≤ μ) (ha : 1 < a) (hn : 0 ≤ N) :
    ∃ n : ℕ, n ≤ r ∧ R ≤ (1+2*μ)*a-n*μ ∧ R ≤ n*((1+2*μ)*N-μ) ∧
      (n = 4 → N = y → c < 1 → R ≤ (1+2*μ)*(1+y)-4*μ) := by
  by_cases hp : N=y ∧ c < 1
  · obtain ⟨i,j,hij,hR⟩ := h.2 hp.2 ha
    have h0 : 0 ≤ 1+2*μ := by linarith
    refine ⟨i+j,hij,?_,?_,?_⟩
    · exact hR.trans (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _) h0) le_rfl)
    · have hu := (min_le_right a (min (i*N) (1-y)+min (j*N) 1)).trans
        (add_le_add (min_le_left _ _) (min_le_left _ _))
      have hu' := mul_le_mul_of_nonneg_left hu h0
      push_cast at hR ⊢
      linarith only [hR,hu']
    · intro hk hNe _
      rw [hk] at hR
      norm_num only [Nat.cast_ofNat] at hR
      have hu : min (i*N) (1-y)+min (j*N) 1 ≤ 1+y := by
        rcases le_or_gt i 1 with hi|hi
        · have hm := mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 1 by exact_mod_cast hi) hn
          linarith only [hm,min_le_left (i*N) (1-y),min_le_right (j*N) 1,hNe]
        · have hm := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ 2 by exact_mod_cast (show j≤2 by omega)) hn
          linarith only [hm,min_le_right (i*N) (1-y),min_le_left (j*N) 1,hNe]
      exact hR.trans (sub_le_sub (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hu) h0) le_rfl)
  obtain ⟨n,hn,hR⟩ := h.1
  refine ⟨n,hn,?_,?_,fun _ h1 h2 => (hp ⟨h1,h2⟩).elim⟩
  · exact hR.trans (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)) le_rfl)
  · linarith only [hR,mul_le_mul_of_nonneg_left (min_le_right a (n*N)) (show 0 ≤ 1+2*μ by linarith)]
end TSP.Charged
