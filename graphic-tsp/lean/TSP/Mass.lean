import TSP.Columns
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} {L : LaminarSystem V} {F : Finset (Finset V)} {A : Finset V}

theorem node_mass {x : E → ℝ} (hx : ∀ e, 0 ≤ x e)
    (hi : Function.Injective (cutRowMap G F)) (hf : F ⊆ L.family)
    (ha : A ∈ L.internalNodes)
    (S M : Finset (Finset V)) (hs : S ⊆ slots L A) (hfS : Disjoint F S)
    (hsb : ∀ B ∈ S, ∃ v, baseShoreFor L.root v = B)
    (hmb : ∀ B ∈ M, (∃ v, baseShoreFor L.root v = B) ∧ ∀ e ∈ G.cut B, x e ≤ 1)
    (ht : ∀ B ∈ slots L A \ S, edgeSum x (G.cut B) ≤ 2) :
    (∑ B ∈ S, edgeSum x (G.cut B)) + (((slots L A \ S) ∩ M).card : ℝ) ≤
    2 * ((slots L A \ S).card : ℝ) := by
  let U := S.biUnion G.cut
  let K := slots L A \ S
  have hd : ∀ B ∈ S, ∀ C ∈ S, B ≠ C → Disjoint (G.cut B) (G.cut C) := by
    intro B hb C hc hne
    apply Finset.disjoint_left.mpr
    intro e heb hec
    obtain ⟨D,hD,hed⟩ := row_hits hi e
    rcases only_slots ha (hs hb) (hs hc) hne (hsb B hb) (hsb C hc) heb hec (hf hD) hed with rfl|rfl
    · exact Finset.disjoint_left.mp hfS hD hb
    · exact Finset.disjoint_left.mp hfS hD hc
  have hu : edgeSum x U = ∑ B ∈ S, edgeSum x (G.cut B) := by
    unfold U edgeSum
    exact Finset.sum_biUnion (fun i hi j hj hij => hd i hi j hj hij)
  have hcov : ∀ e ∈ U, ∃ C ∈ K, e ∈ G.cut C := by
    intro e he
    obtain ⟨B,hb,heb⟩ := mem_biUnion.mp he
    obtain ⟨C,hc,hne,hec⟩ := other_slot ha (hs hb) heb
    exact ⟨C,mem_sdiff.mpr ⟨hc,fun hc' => Finset.disjoint_left.mp (hd C hc' B hb hne) hec heb⟩,hec⟩
  have htotal : edgeSum x U ≤ ∑ C ∈ K, edgeSum x (G.cut C ∩ U) := by
    have hrep : ∀ C, edgeSum x (G.cut C ∩ U) = ∑ e ∈ U, if e ∈ G.cut C then x e else 0 := by
      intro C
      rw [← Finset.sum_filter, Finset.inter_comm, Finset.filter_mem_eq_inter, edgeSum]
    simp_rw [hrep]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e he
    obtain ⟨C,hc,hec⟩ := hcov e he
    have hh := Finset.single_le_sum (s := K) (f := fun D => if e ∈ G.cut D then x e else 0)
      (fun D _ => by split <;> simp [hx]) hc
    simpa only [if_pos hec] using hh
  have hloc (C) (hc : C ∈ K) :
      edgeSum x (G.cut C ∩ U) + (if C ∈ M then (1:ℝ) else 0) ≤ 2 := by
    by_cases hm : C ∈ M
    · rw [if_pos hm]
      have hcol (e) (he : e ∈ G.cut C ∩ U) (D) (hD : D ∈ F) :
          e ∈ G.cut D ↔ D = C := by
        obtain ⟨hec,heu⟩ := mem_inter.mp he
        obtain ⟨B,hb,heb⟩ := mem_biUnion.mp heu
        have hh := mem_sdiff.mp hc
        have hne : B ≠ C := fun h => hh.2 (h ▸ hb)
        refine ⟨fun hed => ?_,fun heq => heq.symm ▸ hec⟩
        exact (only_slots ha (hs hb) hh.1 hne (hsb B hb) (hmb C hm).1 heb hec (hf hD) hed).resolve_left
          (fun h => Finset.disjoint_left.mp hfS hD (h.symm ▸ hb))
      by_cases he : (G.cut C ∩ U).Nonempty
      · obtain ⟨e,he⟩ := he
        have heq : G.cut C ∩ U = {e} := by
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨he,fun f h => columns_separate hi (fun D hD => ?_)⟩
          exact (hcol f h D hD).trans (hcol e he D hD).symm
        rw [heq,edgeSum,Finset.sum_singleton]
        linarith [(hmb C hm).2 e (mem_inter.mp he).1]
      · rw [Finset.not_nonempty_iff_eq_empty.mp he,edgeSum,Finset.sum_empty]
        norm_num
    · rw [if_neg hm, add_zero]
      refine le_trans ?_ (ht C hc)
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left (fun e _ _ => hx e)
  have hsum := Finset.sum_le_sum hloc
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul,nsmul_eq_mul,mul_one] at hsum
  rw [← hu]
  change edgeSum x U + ((K ∩ M).card : ℝ) ≤ 2*(K.card : ℝ)
  linarith only [htotal,hsum]
end TSP.Charged
