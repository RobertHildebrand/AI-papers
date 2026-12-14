import TSP.TwoRounding
import TSP.Chapter10.RootStar
import TSP.DegreeTwoTour
import TSP.Surplus

namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

noncomputable def degreeCharge (k : ℕ) : ℝ := max 0 (667/10-415/max 1 ((k:ℝ)-1))

theorem fee_mono : Monotone degreeCharge := by
  intro a b hab
  unfold degreeCharge
  exact max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (max_le_max le_rfl (sub_le_sub_right (Nat.cast_le.mpr hab) 1))) _)

theorem fee_zero {k : ℕ} (h : k ≤ 7) : degreeCharge k = 0 := by
  have h1 := fee_mono h
  have h2 : degreeCharge 7 = 0 := by norm_num [degreeCharge]
  exact le_antisymm (h1.trans h2.le) (le_max_left _ _)

theorem vertex_prices (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hn : 2 ≤ Fintype.card V) (hw : Winner d x) (C : Cover d x z) (p : V → ℝ)
    (hp : ∀ v, degreeCharge (G.intDegree univ v) ≤ p v) :
    totalH d C ≤ (∑ v, p v) - p d.tree.root := by
  let a := fun i : d.tree.Child => d.tree.parent i
  have hs' (i) (hi : i ∈ C.matching) : SurvivingPositive d x i :=
    survivingExcess_positive d x i (mem_filter.mp (C.link_subset hi)).2.2.1
  have hinj : Set.InjOn a (C.matching : Set d.tree.Child) :=
    fun i hi j hj h => surviving_centers_unique d hs hx hn i j (hs' i hi) (hs' j hj) h
  have hn' : d.tree.root ∉ C.matching.image a := by
    intro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    exact (mem_filter.mp (C.link_subset hi)).2.1 he
  have hsum := sum_le_sum_of_subset_of_nonneg (subset_univ (insert d.tree.root (C.matching.image a)))
    (f:=p) (fun v _ _ => (le_max_left _ _).trans (hp v))
  rw [sum_insert hn',sum_image hinj] at hsum
  refine le_trans ?_ (show (∑ i ∈ C.matching, p (a i)) ≤ _ by linarith only [hsum])
  apply sum_le_sum
  intro i hi
  have hdeg : (d.backGroup i).card + 2 ≤ G.intDegree univ (a i) := by
    have h := dfs_degree_partition d (d.tree.parent i)
    rw [if_neg (mem_filter.mp (C.link_subset hi)).2.1] at h
    have h1 : 1 ≤ childCount d (d.tree.parent i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    have h2 := backGroup_card_le_incoming d i
    unfold a
    omega
  refine le_trans ?_ ((fee_mono hdeg).trans (hp _))
  rw [weight,max_comm]
  unfold degreeCharge
  apply max_le_max le_rfl
  have ht : 0 ≤ backs d i := Nat.cast_nonneg _
  have he : (((d.backGroup i).card + 2:ℕ):ℝ) - 1 = backs d i + 1 := by
    unfold backs
    push_cast
    ring
  rw [he,max_eq_right (by linarith : 1 ≤ backs d i + 1)]
  have h := link_geometry d hs hx hb hw i (C.link_subset hi)
  rw [le_sub_comm,div_le_iff₀ (by linarith : 0 < backs d i + 1)]
  unfold linkValue priceP priceQ
  linarith only [h]

theorem root_discount (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    (hw : Winner d x) (Z : Projection d x₀ x z) (C : Cover d x z) :
    totalH d C ≤ (1927/720)*((d.backEdges.card:ℝ)+1-G.intDegree univ d.tree.root) := by
  obtain ⟨i,hi,_⟩ := root_star_exists d hc (twoVertexConnected_min_degree G hs hc _)
  have hcard := root_star_card d hc i hi
  change (d.group i.1).card = _ at hcard
  rw [group_card] at hcard
  have hh : backs d i.1 + 1 = (G.intDegree univ d.tree.root:ℝ) := by unfold backs; exact_mod_cast hcard
  have hdis : i.1 ∉ C.matching ∪ C.matching.image (unaryNext d) := by
    intro ha
    rcases mem_union.mp ha with h|h
    · exact (mem_filter.mp (C.link_subset h)).2.1 hi
    · obtain ⟨j,hj,hji⟩ := mem_image.mp h
      change d.tree.parent i.1 = d.tree.root at hi
      rw [← hji, projectionLinks_parent d x j (C.link_subset hj)] at hi
      exact j.2 hi
  have hh' := sum_le_sum_of_subset_of_nonneg
    (subset_univ (insert i.1 (C.matching ∪ C.matching.image (unaryNext d))))
    (f:=backs d) (fun v _ _ => Nat.cast_nonneg _)
  rw [sum_insert hdis,sum_union (matching_inj d C).2,sum_image (matching_inj d C).1, ← sum_add_distrib] at hh'
  have hsum : (∑ j, backs d j) = (d.backEdges.card:ℝ) := by
    have h := sum_backGroup_mass d (fun _ => (1:ℝ))
    simp only [edgeSum,sum_const,nsmul_eq_mul,mul_one] at h
    exact h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (∑ j ∈ C.matching,
    (backs d j + backs d (unaryNext d j))) ≤ _ by linarith only [hh',hsum,hh]) (by norm_num : (0:ℝ) ≤ 1927/720))
  rw [mul_sum]
  exact sum_le_sum fun j hj => (link_price d hs hx hb hw j (C.link_subset hj)).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (receiver_back d hs hb Z C j hj)) (by norm_num))
end TSP.Charged
