import TSP.LocalRank
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {L : LaminarSystem V}

theorem slack_sum (hn : 3 ≤ Fintype.card V) (S : Finset (Finset V)) (hS : S ⊆ L.family)
    (hbase : ∀ B ∈ S, ∃ v, baseShoreFor L.root v = B) (w : Finset V → ℝ) :
    (∑ A ∈ L.internalNodes, ∑ C ∈ slots L A ∩ S, w C) = ∑ C ∈ S, w C := by
  have hind (B) (hb : B ∈ S) (hbig : 2 ≤ B.card) : B = L.top := by
    obtain ⟨v,rfl⟩ := hbase B hb
    by_cases hv : v = L.root
    · simp [baseShoreFor,hv,LaminarSystem.top]
    · rw [baseShoreFor,if_neg hv,card_singleton] at hbig; omega
  have hpart : (L.internalNodes.biUnion (fun A => slots L A ∩ S)) = S := by
    apply Finset.Subset.antisymm
    · intro C hc
      obtain ⟨_,_,h⟩ := mem_biUnion.mp hc
      exact (mem_inter.mp h).2
    · intro C hc
      by_cases he : C = L.top
      · subst C
        exact mem_biUnion.mpr ⟨L.top,mem_filter.mpr ⟨L.top_mem,top_card_ge_two _ hn⟩,
          mem_inter.mpr ⟨mem_insert_self _ _,hc⟩⟩
      · obtain ⟨A,ha,hca⟩ := L.exists_parent (hS hc) he
        have hlt := card_lt_card (L.child_spec hca).2.1
        have hp := card_pos.mpr (L.nonempty C (hS hc))
        exact mem_biUnion.mpr ⟨A,mem_filter.mpr ⟨ha,by omega⟩,
          mem_inter.mpr ⟨mem_insert_of_mem hca,hc⟩⟩
  have hu (A B C) (ha : A ∈ L.internalNodes) (hb : B ∈ L.internalNodes)
      (hca : C ∈ slots L A ∩ S) (hcb : C ∈ slots L B ∩ S) : A = B := by
    obtain ⟨haf,hac⟩ := mem_filter.mp ha
    obtain ⟨hbf,hbc⟩ := mem_filter.mp hb
    have hs := (mem_inter.mp hca).2
    rcases mem_insert.mp (mem_inter.mp hca).1 with h|h <;>
      rcases mem_insert.mp (mem_inter.mp hcb).1 with k|k
    · exact h.symm.trans k
    · subst A
      rw [hind C hs hac] at k
      exact (L.top_not_child hbf k).elim
    · subst B
      rw [hind C hs hbc] at h
      exact (L.top_not_child haf h).elim
    · exact L.parent_unique haf hbf h k
  calc
    _ = ∑ C ∈ L.internalNodes.biUnion (fun A => slots L A ∩ S), w C :=
      (Finset.sum_biUnion (fun A ha B hb hn => Finset.disjoint_left.mpr
        (fun C hca hcb => hn (hu A B C ha hb hca hcb)))).symm
    _ = _ := by rw [hpart]

noncomputable def penalty (G : Graph V E) (x : E → ℝ) (B : Finset V) : ℝ :=
  ∑ v ∈ B, max (edgeSum x (G.cut {v})-3) 0

theorem total_net (hs : G.IsSimple) {x : E → ℝ} (hx : G.SubtourFeasible x)
    (hn : 3 ≤ Fintype.card V) (r : V) (B : Finset V) :
    2*(edgeSum x univ - (Fintype.card V : ℝ)) - 2*((degreeSlackVertices G x).card : ℝ) -
      penalty G x B ≤
    ∑ C ∈ (degreeSlackVertices G x).image (baseShoreFor r), net G x (markedSingletons B) C := by
  let S := degreeSlackVertices G x
  let w : V → ℝ := fun v => edgeSum x (G.cut {v})
  have hsum : (∑ v ∈ S, (w v - 2)) = 2*(edgeSum x univ - (Fintype.card V : ℝ)) := by
    have he : (∑ v ∈ S, (w v - 2)) = ∑ v, (w v - 2) := by
      apply Finset.sum_subset (subset_univ _)
      intro v hv h
      have he := hx.2 {v} (singleton_nonempty _) (singleton_compl_nonempty (by omega) v)
      exact sub_eq_zero.mpr (le_antisymm (le_of_not_gt fun hh => h (mem_filter.mpr ⟨hv,hh⟩)) he)
    have hd := sum_degree G x
    simp_rw [loopless_degree_eq_cut G hs.1 x] at hd
    change (∑ v, w v) = _ at hd
    rw [he,sum_sub_distrib,hd,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hr : (∑ v ∈ S, rebate G x (markedSingletons B) (baseShoreFor r v)) ≤ penalty G x B := by
    have hle (v : V) (hv : v ∈ S) :
        rebate G x (markedSingletons B) (baseShoreFor r v) ≤ if v ∈ B then max (w v - 3) 0 else 0 := by
      unfold rebate
      rw [baseShoreFor_cut]
      split_ifs with h k
      · exact le_rfl
      · obtain ⟨u,hu,he⟩ := mem_image.mp h
        by_cases heq : v = r
        · subst v
          have hcard := top_card_ge_two r hn
          rw [baseShoreFor,if_pos rfl] at he
          rw [← he,card_singleton] at hcard
          omega
        · rw [baseShoreFor,if_neg heq] at he
          exact (k (Finset.singleton_injective he ▸ hu)).elim
      · exact le_max_right _ _
      · exact le_rfl
    refine (sum_le_sum hle).trans ?_
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => le_max_right _ _)
  rw [Finset.sum_image (baseShoreFor_injective r hn).injOn]
  have he (v : V) : net G x (markedSingletons B) (baseShoreFor r v) =
      (w v - 2) - 2 - rebate G x (markedSingletons B) (baseShoreFor r v) := by
    unfold net
    rw [baseShoreFor_cut]; unfold w; ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_sub_distrib,hsum,sum_const,nsmul_eq_mul]
  change 2*(edgeSum x univ - (Fintype.card V : ℝ)) - 2*(S.card:ℝ) - penalty G x B ≤ _
  linarith only [hr]

end TSP.Charged
