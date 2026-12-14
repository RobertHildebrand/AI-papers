import Base
noncomputable section
open Matrix Set MeasureTheory
namespace Delta
variable {n : ℕ}

lemma total {α : Type} (F : Finset α) (Q : α → Set (V n)) (K : Set (V n))
    (hK : IsCompact K) (hq : ∀ x ∈ F, IsCompact (Q x))
    (hs : ∀ x ∈ F, Q x ⊆ K) (L : ℝ) (_hl : 0 ≤ L)
    (hm : ∀ c : V n, ∀ G : Finset α, G ⊆ F → (∀ x ∈ G, c ∈ Q x) → (G.card:ℝ) ≤ L) :
    ∑ x ∈ F, volume.real (Q x) ≤ L * volume.real K := by
  classical
  have hi (S : Set (V n)) (hh : IsCompact S) :
      Integrable (S.indicator (1 : V n → ℝ)) volume :=
    (integrable_indicator_iff hh.measurableSet).mpr (integrableOn_const hh.measure_lt_top.ne)
  have ht (x) (hx : x ∈ F) := hi _ (hq x hx)
  have hu : (fun c => ∑ x ∈ F, (Q x).indicator (1 : V n → ℝ) c) ≤
      fun c => L * K.indicator (1 : V n → ℝ) c := by
    intro c
    let G := F.filter (fun x => c ∈ Q x)
    have hg : G ⊆ F := Finset.filter_subset _ _
    have hh : ∀ x ∈ G, c ∈ Q x := fun x hx => (Finset.mem_filter.mp hx).2
    change (∑ x ∈ F, (Q x).indicator (1 : V n → ℝ) c) ≤ L * K.indicator (1 : V n → ℝ) c
    have he : (∑ x ∈ F, (Q x).indicator (1 : V n → ℝ) c) = (G.card:ℝ) := by
      simp [G,Set.indicator]
    rw [he]
    by_cases hc : c ∈ K
    · simpa [hc] using hm c G hg hh
    · have he' : G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hc (hs x (hg hx) (hh x hx))
      simp [he',hc]
  have hh := integral_mono (integrable_finsetSum F ht) ((hi K hK).const_mul L) hu
  rw [integral_finsetSum F ht, integral_const_mul, integral_indicator_one hK.measurableSet] at hh
  refine le_trans (Finset.sum_le_sum fun x hx => ?_) hh
  exact (integral_indicator_one (μ := volume) (hq x hx).measurableSet).symm.le

def rad (n : ℕ) : ℝ := 5*n
def mult (n : ℕ) : ℝ := ((2*rad n+2)/(2*cubeRad n))^n
lemma count {α : Type} (F : Finset α) (g : α → V n)
    (hb : ∀ x ∈ F, oneNorm (g x) ≤ rad n)
    (hd : ∀ x ∈ F, ∀ y ∈ F, oneNorm (g x - g y) < 1 → x = y) :
    (F.card : ℝ) ≤ mult n := by
  classical
  let r := cubeRad n
  let R := rad n
  have hr : 0 < r := by unfold r cubeRad; positivity
  have hr1 : r ≤ 1 := by unfold r cubeRad; rw [div_le_iff₀ (by positivity)]; linarith
  have hr2 : 0 ≤ R := by unfold R rad; positivity
  let Q := fun x => Icc (fun i => g x i - r) (fun i => g x i + r)
  let K : Set (V n) := Icc (fun _ => -R-1) (fun _ => R+1)
  have hs : ∀ x ∈ F, Q x ⊆ K := by
    intro x hx c hc
    have hh (i : Fin n) : |g x i| ≤ R :=
      (Finset.single_le_sum (f:=fun j => |g x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (hb x hx)
    constructor
    · intro i; change -R-1 ≤ c i
      linarith [(abs_le.mp (hh i)).1,show g x i-r ≤ c i from hc.1 i]
    · intro i; change c i ≤ R+1
      linarith [(abs_le.mp (hh i)).2,show c i ≤ g x i+r from hc.2 i]
  have hh := total F Q K isCompact_Icc (fun _ _ => isCompact_Icc) hs 1 zero_le_one
  have hm : ∀ c : V n, ∀ G : Finset α, G ⊆ F → (∀ x ∈ G, c ∈ Q x) → (G.card:ℝ) ≤ 1 := by
    intro c G hg hq
    suffices G.card ≤ 1 by exact_mod_cast this
    apply Finset.card_le_one.mpr
    intro x hx y hy
    apply hd x (hg hx) y (hg hy)
    have ht : oneNorm (g x - g y) ≤ ∑ _i : Fin n, 2*r := by
      apply Finset.sum_le_sum
      intro i _
      rw [Pi.sub_apply,abs_le]
      have hx1 : g x i - r ≤ c i := (hq x hx).1 i
      have hx2 : c i ≤ g x i + r := (hq x hx).2 i
      have hy1 : g y i - r ≤ c i := (hq y hy).1 i
      have hy2 : c i ≤ g y i + r := (hq y hy).2 i
      constructor <;> linarith
    apply ht.trans_lt
    simp [r,cubeRad]
    field_simp
    linarith
  have hv (x : α) : volume.real (Q x) = (2*r)^n := by
    simp [Measure.real,Q,Real.volume_Icc_pi,show ∀ a : ℝ, a+r-(a-r)=2*r by intro; ring,
      ENNReal.toReal_ofReal hr.le]
  have hk : volume.real K = (2*R+2)^n := by
    simp [Measure.real,K,Real.volume_Icc_pi,show R+1-(-R-1)=2*R+2 by ring,
      ENNReal.toReal_ofReal (show 0 ≤ 2*R+2 by positivity)]
  change _ ≤ ((2*R+2)/(2*r))^n
  rw [div_pow,le_div_iff₀ (by positivity)]
  simpa [hv,hk] using hh hm
end Delta
