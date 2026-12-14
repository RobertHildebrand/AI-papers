import TSP.Reserves
namespace TSP.Charged
open Improvements20261105 ScoredParameters
set_option maxHeartbeats 8000000

def RampCuts (r : ℕ) (a N y c μ R : ℝ) : Prop :=
  R ≤ 0 ∨ R ≤ 3*((1+2*μ)*N-μ) ∨
  (4 ≤ r ∧ R ≤ (1+2*μ)*a-4*μ ∧ R ≤ 4*((1+2*μ)*N-μ) ∧
      (N = y → c < 1 → R ≤ (1+2*μ)*(1+y)-4*μ)) ∨
  ∃ n : ℕ, 5 ≤ n ∧ n ≤ 8 ∧ n ≤ r ∧ R ≤ (1+2*μ)*a-n*μ ∧ R ≤ n*((1+2*μ)*N-μ)

theorem to_cuts {r : ℕ} {a N y c μ R : ℝ} (h : RampBound r a N y c μ R)
    (hμ : 9/20 ≤ μ) (ha : 1 < a) (ha' : a ≤ 2) (hn : 0 ≤ N) :
    RampCuts r a N y c μ R := by
  obtain ⟨n,hc,h1,h2,h3⟩ := ramp_count h (by linarith) ha hn
  by_cases hR : R ≤ 0
  · exact Or.inl hR
  have hpos : 0 ≤ (1+2*μ)*N-μ := by
    by_contra! hbad
    exact hR (h2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hbad.le))
  right
  rcases le_or_gt n 3 with hsmall|hlarge
  · exact Or.inl (h2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hsmall) hpos))
  right
  by_cases h4 : n = 4
  · subst n
    push_cast at h1 h2
    exact Or.inl ⟨hc,h1,h2,h3 rfl⟩
  have hl : n ≤ 8 := by
    by_contra h9
    have he : (9:ℝ) ≤ n := by exact_mod_cast (show 9 ≤ n by omega)
    linarith only [hR,h1,hμ,mul_le_mul_of_nonneg_right he (show 0 ≤ μ by linarith),
      mul_le_mul_of_nonneg_left ha' (show 0 ≤ 1+2*μ by linarith)]
  exact Or.inr ⟨n,by omega,hl,hc,h1,h2⟩

def Costs (r : ℕ) (a N y c J : ℝ) : Prop :=
  (∃ R, RampCuts r a N y c (1/2) R ∧ J ≤ 24*R) ∨
  (∃ R, RampCuts r a N y c (9/20) R ∧ 19*J ≤ 360*R+96*(100/57*a)-132)

theorem cost_cases {r : ℕ} {a N y c J : ℝ} (h : Mix r a N y c J)
    (ha : 1 < a) (ha' : a ≤ 2) (hn : 0 ≤ N) : Costs r a N y c J := by
  obtain ⟨R,S,hR,hS,hJ⟩ := h
  unfold massSlope at hJ
  rcases le_max_iff.mp hJ with h1|h2
  · exact Or.inl ⟨R,to_cuts hR (by norm_num) ha ha' hn,
      h1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))⟩
  · refine Or.inr ⟨S,to_cuts hS le_rfl ha ha' hn,?_⟩
    linarith only [h2,min_le_right ((r:ℝ)-1) (S-(1-2*(9/20))),min_le_right ((r:ℝ)-1) (100/57*a-1)]

theorem cost_two {a N y c J : ℝ} (h : Mix 2 a N y c J) : J ≤ 24 := by
  obtain ⟨R,S,_,_,hJ⟩ := h
  refine hJ.trans (max_le ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 24)).trans (by norm_num)
  · refine (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 360/19))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 96/19))).trans ?_
    norm_num

theorem cost_low {r : ℕ} {a N y c J : ℝ} (h : Mix r a N y c J)
    (ha : a ≤ 1) : J ≤ 36 := by
  obtain ⟨R,S,⟨⟨i,_,hr⟩,_⟩,⟨⟨j,_,hs⟩,_⟩,hJ⟩ := h
  have hR : R ≤ 3/2 := by
    by_cases h0 : i=0
    · subst i; simp at hr; linarith [min_le_right a 0]
    have hi : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    linarith only [hr,ha,hi,min_le_left a (i*N)]
  have hS : S ≤ 29/20 := by
    by_cases h0 : j=0
    · subst j; simp at hs; linarith [min_le_right a 0]
    have hj : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith only [hs,ha,hj,min_le_left a (j*N)]
  unfold massSlope at hJ
  rcases le_max_iff.mp hJ with h1|h2
  · linarith only [h1,hR,min_le_right ((r:ℝ)-1) R]
  · linarith only [h2,hS,ha,min_le_right ((r:ℝ)-1) (S-(1-2*(9/20))),min_le_right ((r:ℝ)-1) (100/57*a-1)]
end TSP.Charged
