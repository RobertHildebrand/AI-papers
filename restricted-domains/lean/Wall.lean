import Arrangement
import Fiber
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Grid
variable {L J N T : Type} [Fintype L] [Fintype J] [Fintype N] [Fintype T]
variable {a : L → J → ℝ} {b : L → ℝ} {U : Set (J → ℝ)}

omit [Fintype L] in
theorem move_in (hc : Convex ℝ U) {x y} (hx : x ∈ U) (hy : y ∈ U)
    (s : Finset L) (i : L) (hi : side a b y i ≠ 0) :
    ∃ z ∈ U, side a b z i ≠ 0 ∧ ∀ j ∈ s, side a b x j ≠ 0 →
      0 < side a b x j * side a b z j := by
  by_cases h : side a b x i ≠ 0
  · exact ⟨x,hx,h,fun j _ hj => mul_self_pos.mpr hj⟩
  push Not at h
  let g := fun e : ℝ => (1-e) • x + e • y
  have hh : ∀ᶠ e in 𝓝 (0:ℝ), ∀ j ∈ s, side a b x j ≠ 0 →
      0 < side a b x j * side a b (g e) j := by
    apply eventually_all_finite s.finite_toSet |>.mpr
    intro j _
    by_cases h0 : side a b x j = 0
    · simp [h0]
    have ct : Continuous fun e => side a b x j * side a b (g e) j :=
      continuous_const.mul (((form (a j)).toContinuousLinearMap.continuous.comp
        (show Continuous g by unfold g; fun_prop)).add continuous_const)
    exact (ct.continuousAt.eventually (eventually_gt_nhds
      (show 0 < side a b x j * side a b (g 0) j by simpa [g] using mul_self_pos.mpr h0))).mono
        fun _ hh' _ => hh'
  obtain ⟨e,⟨he,he1⟩,he0⟩ := (((hh.and (eventually_lt_nhds
    (by norm_num : (0:ℝ) < 1))).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s:=Set.Ioi (0:ℝ)))).exists
  have hpos : 0 < e := he0
  refine ⟨g e,hc hx hy (by linarith) hpos.le (by ring),?_,he⟩
  have eq : side a b (g e) i = e * side a b y i := by
    unfold side g
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold side at h
    linear_combination (1-e) * h
  rw [eq]
  exact mul_ne_zero hpos.ne' hi

theorem avoid_walls (hc : Convex ℝ U) (proper : ∀ i, ∃ y ∈ U, side a b y i ≠ 0)
    (s : Finset L) {x} (hx : x ∈ U) :
    ∃ z ∈ U, (∀ i ∈ s, side a b z i ≠ 0) ∧
      ∀ i, side a b x i ≠ 0 → 0 < side a b x i * side a b z i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,hx,by simp,fun i hi => mul_self_pos.mpr hi⟩
  | @insert i s _ ih =>
    obtain ⟨y,hy,hi⟩ := proper i
    obtain ⟨v,hv,hv',ev⟩ := ih
    obtain ⟨z,hz,hzi,hz'⟩ := move_in hc hv hy univ i hi
    refine ⟨z,hz,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact hzi
      exact right_ne_zero_of_mul (hz' j (mem_univ _) (hv' j h)).ne'
    intro j hj
    have p := ev j hj
    have q := hz' j (mem_univ _) (right_ne_zero_of_mul p.ne')
    rcases mul_pos_iff.mp p with h|h <;> rcases mul_pos_iff.mp q with g|g
    · exact mul_pos h.1 g.2
    · linarith [h.2,g.1]
    · linarith [h.2,g.1]
    exact mul_pos_of_neg_of_neg h.1 g.2

theorem wall_bound {A : Finset (N → ℝ)} {c : T → N → ℤ} {D : Set (T → ℝ)}
    (hn : A.Nonempty) (g : (T → ℝ) → J → ℝ) (hg : Set.MapsTo g D U)
    (hc : Convex ℝ U) (proper : ∀ i, ∃ y ∈ U, side a b y i ≠ 0)
    (cross : ∀ t ∈ D, ∀ u ∈ D, Disjoint (optimal A c t) (optimal A c u) →
      ∃ i, side a b (g t) i * side a b (g u) i < 0) :
    (criticalRegions A c D).ncard ≤ (active a b U).card := by
  rw [regions_equal]
  choose! t ht he _x _hx _hf using fun F (hF : F ∈ critical A c D) => critical_rep hn hF
  choose! z hz hz' hp using fun F hF =>
    avoid_walls hc proper univ (hg (ht F hF))
  let code := fun F => univ.filter (fun i => 0 < side a b (z F) i)
  apply le_trans _ (sign_bound a b U hc)
  rw [← Set.ncard_coe_finset]
  have hm : Set.MapsTo code (critical A c D) (↑(signs a b U) : Set _) := by
    intro F hF
    apply mem_filter.mpr
    refine ⟨mem_univ _,z F,hz F hF,fun i => ⟨fun h => (mem_filter.mp h).2,?_⟩⟩
    intro h
    exact lt_of_le_of_ne (le_of_not_gt (fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)))
      (hz' F hF i (mem_univ _))
  apply Set.ncard_le_ncard_of_injOn code hm _ (signs a b U).finite_toSet
  intro F hF G hG e
  by_contra ne
  have hd : Disjoint (optimal A c (t F)) (optimal A c (t G)) := by
    rw [he F hF,he G hG]
    exact Set.disjoint_left.mpr fun _ hf hg' => ne (common_opt hF hG hf hg')
  obtain ⟨i,hi⟩ := cross _ (ht F hF) _ (ht G hG) hd
  have iff' : 0 < side a b (z F) i ↔ 0 < side a b (z G) i := by
    simpa [code] using (show i ∈ code F ↔ i ∈ code G by rw [e])
  have p := hp F hF i (left_ne_zero_of_mul hi.ne)
  have q := hp G hG i (right_ne_zero_of_mul hi.ne)
  rcases mul_neg_iff.mp hi with h|h
  · have lt := pos_of_mul_pos_right p h.1.le
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h.2.le (iff'.mp lt).le)) q
  · have lt := pos_of_mul_pos_right q h.2.le
    exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg h.1.le (iff'.mpr lt).le)) p
end Grid
