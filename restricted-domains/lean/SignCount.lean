import Zono
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Grid
variable {L J N T : Type} [Fintype L] [Fintype J] [Fintype N] [Fintype T]
variable {a : L → J → ℝ} {b : L → ℝ} {U : Set (J → ℝ)}

theorem wall_signs {A : Finset (N → ℝ)} {c : T → N → ℤ} {D : Set (T → ℝ)}
    (hn : A.Nonempty) (g : (T → ℝ) → J → ℝ) (hg : Set.MapsTo g D U)
    (hc : Convex ℝ U) (proper : ∀ i, ∃ y ∈ U, side a b y i ≠ 0)
    (cross : ∀ t ∈ D, ∀ u ∈ D, Disjoint (optimal A c t) (optimal A c u) →
      ∃ i, side a b (g t) i * side a b (g u) i < 0) :
    (criticalRegions A c D).ncard ≤ (signs a b U).card := by
  rw [regions_equal]
  choose! t ht he _x _hx _hf using fun F (hF : F ∈ critical A c D) => critical_rep hn hF
  choose! z hz hz' hp using fun F hF =>
    avoid_walls hc proper univ (hg (ht F hF))
  let code := fun F => univ.filter (fun i => 0 < side a b (z F) i)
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
