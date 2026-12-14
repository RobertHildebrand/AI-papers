import TSP.TreeSum
namespace TSP.Charged
open Graph Chapter05 Chapter10 Improvements20261105 Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Weighted rank directly on the uncapped extreme support. The error only
    counts mass exceeding three at the marked vertices. -/
theorem weighted_rank {G : Graph V E} (d : DFSData G) (hs : G.IsSimple) {x : E → ℝ}
    (hx : x ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x e)
    (hn : 3 ≤ Fintype.card V) (B : Finset V)
    (hB : ∀ v ∈ B, EligibleVertex d x v ∧ ¬PartitionableVertex G x v)
    (hcap : ∀ v ∈ B, ∀ e ∈ G.cut {v}, x e ≤ 1) :
    2*(Fintype.card E : ℝ) + B.card + 2*(edgeSum x Finset.univ - (Fintype.card V : ℝ))
      - penalty G x B + 6 ≤ 4*(Fintype.card V : ℝ) := by
  have hempty : LaminarFamily (∅ : Finset (Finset V)) := by intro A hA; simp at hA
  obtain ⟨F, _, hlam, htight, hspan⟩ := exists_laminar_tight_span_extension G hx.1 hpositive
    d.tree.root ∅ hempty (by intro A hA; simp at hA)
  have hfull : ∀ A, edgeSum x (G.cut A) = 2 → incidence (G.cut A) ∈ tightCutSpan G F := by
    intro A hA
    by_cases hr : d.tree.root ∈ A
    · have hc := hspan Aᶜ (tight_shore_of_avoids G x d.tree.root Aᶜ (by simpa using hr)
        (by simpa only [cut_complement] using hA))
      simpa only [cut_complement] using hc
    · exact hspan A (tight_shore_of_avoids G x d.tree.root A hr hA)
  let L := augmentedLaminar G x d.tree.root (by omega) F hlam htight
  let S := nontightShores G x L
  have hdis : Disjoint F S := by
    apply Finset.disjoint_left.mpr
    intro A hF hS
    exact (Finset.mem_filter.mp hS).2 (htight A hF).2.2
  have hsub : F ∪ S ⊆ L.family := by
    intro A hA
    rcases Finset.mem_union.mp hA with hf | hs
    · exact Finset.mem_union_left _ hf
    · exact (Finset.mem_filter.mp hs).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis] at hcard
  have hslack : S.card = (degreeSlackVertices G x).card :=
    augmented_nontight_card G hx.1 d.tree.root hn F hlam htight
  have hrank := extreme_support_card_le_spanning_family G hx hpositive F hfull
  have hid := L.family_deficiency_identity
  have heq : S = (degreeSlackVertices G x).image (baseShoreFor d.tree.root) :=
    augmented_nontight_eq G hx.1 d.tree.root (by omega) F hlam htight
  have hbase : ∀ C ∈ S, ∃ v, baseShoreFor L.root v = C := by
    rw [heq]
    intro C hC
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨v,rfl⟩
  have hmb : ∀ C ∈ markedSingletons B, (∃ v, baseShoreFor L.root v = C) ∧
      ∀ e ∈ G.cut C, x e ≤ 1 := by
    intro C hC
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hC
    refine ⟨⟨v,?_⟩,hcap v hv⟩
    exact if_neg (hB v hv).1.1
  have ht := augmented_internal_tight G x d.tree.root (by omega) F hlam htight
  have hl (A) (hA : A ∈ L.internalNodes) :=
    local_rank hx.1.1 (spanning_cut_rows_injective G hx hpositive F hfull)
      (L:=L) (fun _ h => Finset.mem_union_left _ h) hA (markedSingletons B) hdis hbase hmb
      (marked_children_card_lt d hx.1 (by omega) L rfl ht B (fun v hv => (hB v hv).1)
        A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2)
      (eligible_local_half_rank d hx.1 (by omega) L rfl ht B hB A hA)
  have hres := Finset.sum_le_sum hl
  have hM : markedSingletons B ⊆ L.family := by
    intro C hC
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hC
    exact L.singleton_mem v (hB v hv).1.1
  have htop : L.top ∉ markedSingletons B := by
    intro hm
    obtain ⟨v,_,he⟩ := Finset.mem_image.mp hm
    have hc : 2 ≤ L.top.card := top_card_ge_two _ hn
    rw [← he,Finset.card_singleton] at hc
    omega
  have hcount := L.child_inter_sum_eq _ hM htop
  rw [markedSingletons,Finset.card_image_of_injective _ Finset.singleton_injective] at hcount
  have hcount' : (∑ A ∈ L.internalNodes, (L.children A ∩ markedSingletons B).card) = B.card := hcount
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Nat.cast_sum,← Nat.cast_sum,hcount',
    slack_sum hn S (Finset.filter_subset _ _) hbase, heq] at hres
  have hnet := total_net hs hx.1 hn d.tree.root B
  have hbound : Fintype.card E + (degreeSlackVertices G x).card + L.deficiency + 3 ≤
      2 * Fintype.card V := by omega
  have hb : (Fintype.card E : ℝ) + (degreeSlackVertices G x).card + (L.deficiency:ℝ) + 3 ≤
      2 * (Fintype.card V : ℝ) := by exact_mod_cast hbound
  unfold LaminarSystem.deficiency at hb
  linarith only [hb,hnet,hres]

#print axioms weighted_rank
end TSP.Charged
