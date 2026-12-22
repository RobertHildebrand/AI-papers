import EChart
noncomputable section
open Finset Filter Topology
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J]

theorem both_rays (j : J) (t : Option J → ℝ)
    (hu : t (some j) < t none) (hp : 0 < t (some j))
    (h : ∀ i, i ≠ j → 0 < t (some i) ∧ t (some i) < t (some j)) :
    t ∈ rays (ordered j) ∧ t ∈ rays (flank j) := by
  have hn := hp.trans hu
  let v := (t none)⁻¹ • t
  let u := (t (some j))⁻¹ • t
  have e : v none = 1 := inv_mul_cancel₀ hn.ne'
  have a : v (some j) < 1 := by
    change (t none)⁻¹*t (some j) < 1
    rw [inv_mul_eq_div]
    exact (div_lt_one hn).mpr hu
  have p : ∀ i, 0 < v (some i) := by
    intro i
    exact mul_pos (inv_pos.mpr hn) (by by_cases he : i = j; rw [he]; exact hp; exact (h i he).1)
  have b : ∀ i, i ≠ j → v (some i) < v (some j) :=
    fun i hi => mul_lt_mul_of_pos_left (h i hi).2 (inv_pos.mpr hn)
  have sub : ordered j ⊆ chart none false := fun _ hx => ⟨hx.1,by simp⟩
  have ev : ∀ᶠ s in 𝓝 v, ∀ i, 0 < s (some i) ∧ s (some i) ≤ s (some j) := by
    apply eventually_all.mpr
    intro i
    apply Filter.Eventually.and ((continuous_apply _).continuousAt.eventually (eventually_gt_nhds (p i)))
    by_cases he : i = j
    · subst i;simp
    exact ((continuous_apply (some i)).continuousAt.eventually_lt (continuous_apply (some j)).continuousAt
      (b i he)).mono fun _ hv => hv.le
  have ev' : ∀ᶠ s in 𝓝 v, s (some j) < 1 :=
    (continuous_apply _).continuousAt.eventually (eventually_lt_nhds a)
  have vo := (local_region sub (plane_in none e)
    ((ev'.and ev).mono fun _ hs hd => ⟨hd.1,hs.1.le,fun i => ⟨(hs.2 i).1.le,(hs.2 i).2⟩⟩)).2
  have uc : (fun i => u (some i)) ∈ intrinsicInterior ℝ (cube j) := by
    apply cube_in j (fun i => u (some i)) (inv_mul_cancel₀ hp.ne')
    intro i hi
    change 0 < (t (some j))⁻¹*t (some i) ∧ (t (some j))⁻¹*t (some i) < 1
    rw [inv_mul_eq_div]
    exact ⟨div_pos (h i hi).1 hp,(div_lt_one hp).mpr (h i hi).2⟩
  have us : 1 < u none := by
    change 1 < (t (some j))⁻¹*t none
    rw [inv_mul_eq_div]
    exact (one_lt_div hp).mpr hu
  have ue : pair (u none) (fun i => u (some i)) = u := by ext i;cases i <;> rfl
  have uf := flank_in j _ _ us uc
  rw [ue] at uf
  exact ⟨⟨v,vo,t none,hn,(smul_inv_smul₀ hn.ne' t).symm⟩,
    ⟨u,uf,t (some j),hp,(smul_inv_smul₀ hp.ne' t).symm⟩⟩

theorem common_closure (j : J) (t : Option J → ℝ)
    (hu : t (some j) ≤ t none) (h : ∀ i, 0 ≤ t (some i) ∧ t (some i) ≤ t (some j)) :
    t ∈ closure (rays (ordered j)) ∧ t ∈ closure (rays (flank j)) := by
  let c := pair 3 (fun i : J => if i = j then 2 else 1)
  let g := fun a : ℝ => t + a • c
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have eq : g 0 = t := by simp [g]
  have ok (a : ℝ) (ha : 0 < a) : g a ∈ rays (ordered j) ∩ rays (flank j) := by
    apply both_rays
    · simp [g,c,pair];linarith
    · simp [g,c,pair];linarith [(h j).1]
    intro i hi
    simp [g,c,pair,hi]
    constructor <;> linarith [(h i).1,(h i).2]
  have cc : t ∈ closure (rays (ordered j) ∩ rays (flank j)) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    rw [← eq] at hU
    have ev : ∀ᶠ a in 𝓝[>] (0:ℝ), g a ∈ U :=
      (hg.continuousAt.eventually hU).filter_mono nhdsWithin_le_nhds
    obtain ⟨a,ha,ha'⟩ := (ev.and eventually_mem_nhdsWithin).exists
    exact ⟨g a,ha,ok a ha'⟩
  exact ⟨closure_mono Set.inter_subset_left cc,closure_mono Set.inter_subset_right cc⟩

theorem order_eq (j : J) (S : Finset (Option J → ℝ)) :
    cap (ordered j) S = cap (flank j) S := by
  apply le_antisymm
  · obtain ⟨B,sub,w,e⟩ := best (ordered j) S
    rw [← e]
    apply cap_le sub
    apply (closure_wins _ _).mpr
    intro x hx
    obtain ⟨t,ht,lt⟩ := w x hx
    have h := intrinsicInterior_subset ht
    exact ⟨t,(common_closure j t (h.2.1.trans h.1.ge) h.2.2).2,lt⟩
  obtain ⟨B,sub,w,e⟩ := best (flank j) S
  rw [← e]
  apply cap_le sub
  apply (closure_wins _ _).mpr
  intro x hx
  obtain ⟨t,ht,lt⟩ := w x hx
  have h := intrinsicInterior_subset ht
  have eq : t (some j) = 1 := h.2.1
  exact ⟨t,(common_closure j t (eq.le.trans h.1)
    (fun i => ⟨(h.2.2 i).1,(h.2.2 i).2.trans eq.ge⟩)).1,lt⟩
end Sector
