import TSP.Mass
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {L : LaminarSystem V} {F : Finset (Finset V)} {A : Finset V}

noncomputable def rebate (G : Graph V E) (x : E → ℝ) (M : Finset (Finset V)) (C : Finset V) : ℝ :=
  if C ∈ M then max (edgeSum x (G.cut C)-3) 0 else 0

noncomputable def net (G : Graph V E) (x : E → ℝ) (M : Finset (Finset V)) (C : Finset V) : ℝ :=
  edgeSum x (G.cut C) - 4 - rebate G x M C

theorem local_rank {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hi : Function.Injective (cutRowMap G F)) (hf : F ⊆ L.family)
    (ha : A ∈ L.internalNodes) (M : Finset (Finset V))
    (hfS : Disjoint F (nontightShores G x L))
    (hsb : ∀ B ∈ nontightShores G x L, ∃ v, baseShoreFor L.root v = B)
    (hmb : ∀ B ∈ M, (∃ v, baseShoreFor L.root v = B) ∧ ∀ e ∈ G.cut B, x e ≤ 1)
    (hlt : (L.children A ∩ M).card < (L.children A).card)
    (hbin : (L.children A ∩ M).card ≤ 2 * ((L.children A).card - 2) +
      (L.children A ∩ nontightShores G x L).card) :
    (∑ C ∈ slots L A ∩ nontightShores G x L, net G x M C) +
      ((L.children A ∩ M).card : ℝ) ≤ 2 * (((L.children A).card - 2 : ℕ) : ℝ) := by
  let S := slots L A ∩ nontightShores G x L
  let K := slots L A \ S
  have hs : S ⊆ slots L A := inter_subset_left
  have hsn : S ⊆ nontightShores G x L := inter_subset_right
  have ha' := mem_filter.mp ha
  have hh := L.internal_two_children ha'.1 ha'.2
  have hsub : L.children A ⊆ slots L A := subset_insert _ _
  have hk : K.card + S.card = (L.children A).card + 1 := by
    have hne : A ∉ L.children A := fun h => (Finset.ssubset_iff_subset_ne.mp (L.child_spec h).2.1).2 rfl
    rw [← Finset.card_insert_of_notMem hne]
    exact card_sdiff_add_card_eq_card hs
  have hsum := node_mass hx hi hf ha S M hs (Finset.disjoint_left.mpr
    (fun _ h h' => Finset.disjoint_left.mp hfS h (hsn h'))) (fun B hb => hsb B (hsn hb)) hmb (by
      intro B hb
      obtain ⟨h',he⟩ := mem_sdiff.mp hb
      exact le_of_eq (of_not_not (fun h => he (mem_inter.mpr ⟨h',mem_filter.mpr ⟨slot_mem ha'.1 h',h⟩⟩))))
  have hnet : (∑ C ∈ S, net G x M C) ≤ (∑ C ∈ S, edgeSum x (G.cut C)) - 4 * (S.card : ℝ) := by
    have hle := Finset.sum_le_sum (s:=S) (f:=net G x M)
      (g:=fun C => edgeSum x (G.cut C) - 4) (by
        intro C _
        exact sub_le_self _ (by unfold rebate; split; exact le_max_right _ _; exact le_rfl))
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (S.card:ℝ)] at hle
    exact hle
  have hraw (h : (L.children A ∩ M).card + 2 * K.card + 2 ≤
        2 * ((L.children A).card - 2) + (K ∩ M).card + 4*S.card + 2) :
      (∑ C ∈ S, net G x M C) + ((L.children A ∩ M).card : ℝ) ≤
        2 * (((L.children A).card - 2 : ℕ) : ℝ) := by
    have hr : ((L.children A ∩ M).card : ℝ) + 2*(K.card:ℝ) + 2 ≤
        2 * (((L.children A).card - 2 : ℕ):ℝ) + ((K ∩ M).card : ℝ) + 4*(S.card:ℝ) + 2 := by
      exact_mod_cast h
    change (∑ B ∈ S, edgeSum x (G.cut B)) + ((K ∩ M).card : ℝ) ≤ 2 * (K.card : ℝ) at hsum
    linarith only [hr,hnet,hsum]
  have hb : (L.children A ∩ M).card ≤ (K ∩ M).card + (S ∩ M).card := by
    have hsub' : L.children A ∩ M ⊆ (K ∩ M) ∪ (S ∩ M) := by
      intro C hc
      obtain ⟨hc1,hc2⟩ := mem_inter.mp hc
      by_cases h : C ∈ S
      · exact mem_union_right _ (mem_inter.mpr ⟨h,hc2⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hsub hc1,h⟩,hc2⟩)
    exact (card_le_card hsub').trans (card_union_le _ _)
  have hsm : (S ∩ M).card ≤ S.card := card_le_card inter_subset_left
  change (∑ C ∈ S, net G x M C) + _ ≤ _
  by_cases hz : S.card = 0
  · have hi' : (L.children A ∩ nontightShores G x L).card ≤ S.card :=
      card_le_card (Finset.inter_subset_inter hsub (Finset.Subset.refl _))
    rw [card_eq_zero.mp hz, sum_empty, zero_add]
    exact_mod_cast (show (L.children A ∩ M).card ≤ 2*((L.children A).card-2) by omega)
  by_cases h2 : 2 ≤ S.card
  · apply hraw; omega
  by_cases h0 : (S ∩ M).card = 0
  · apply hraw; omega
  have hone : S.card = 1 := by omega
  obtain ⟨C,hC⟩ := Finset.card_eq_one.mp hone
  have hm : C ∈ M := by
    obtain ⟨B,hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    rw [hC,mem_inter,mem_singleton] at hb
    exact hb.1 ▸ hb.2
  rw [hC,sum_singleton,net,rebate,if_pos hm]
  have hr : ((L.children A ∩ M).card:ℝ) ≤ 2*(((L.children A).card-2:ℕ):ℝ) + 1 := by
    exact_mod_cast (show (L.children A ∩ M).card ≤ 2*((L.children A).card-2)+1 by omega)
  linarith only [hr,le_max_left (edgeSum x (G.cut C) - 3) 0]
end TSP.Charged
