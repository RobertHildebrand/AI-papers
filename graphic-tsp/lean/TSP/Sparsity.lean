import TSP.TreeSum
import TSP.SupportExtreme
import TSP.MathlibInterface.Optimization
namespace TSP.Charged
open Graph Chapter10 Improvements20261105 Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- No DFS, capping, optimality or marked vertices are needed. -/
theorem sparse_positive {G : Graph V E} (hs : G.IsSimple) {x : E → ℝ}
    (hx : x ∈ G.subtourPolytope.extremePoints ℝ) (hpositive : ∀ e, 0 < x e)
    (hn : 3 ≤ Fintype.card V) :
    (Fintype.card E : ℝ) + edgeSum x Finset.univ + 3 ≤ 3*(Fintype.card V : ℝ) := by
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hempty : LaminarFamily (∅ : Finset (Finset V)) := by intro A hA; simp at hA
  obtain ⟨F, _, hlam, htight, hspan⟩ := exists_laminar_tight_span_extension G hx.1 hpositive
    root ∅ hempty (by intro A hA; simp at hA)
  have hfull : ∀ A, edgeSum x (G.cut A) = 2 → incidence (G.cut A) ∈ tightCutSpan G F := by
    intro A hA
    by_cases hr : root ∈ A
    · have hc := hspan Aᶜ (tight_shore_of_avoids G x root Aᶜ (by simpa using hr)
        (by simpa only [cut_complement] using hA))
      simpa only [cut_complement] using hc
    · exact hspan A (tight_shore_of_avoids G x root A hr hA)
  let L := augmentedLaminar G x root (by omega) F hlam htight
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
    augmented_nontight_card G hx.1 root hn F hlam htight
  have hrank := extreme_support_card_le_spanning_family G hx hpositive F hfull
  have hid := L.family_deficiency_identity
  have heq : S = (degreeSlackVertices G x).image (baseShoreFor root) :=
    augmented_nontight_eq G hx.1 root (by omega) F hlam htight
  have hbase : ∀ C ∈ S, ∃ v, baseShoreFor L.root v = C := by
    rw [heq]
    intro C hC
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hC
    exact ⟨v,rfl⟩
  have hl (A) (hA : A ∈ L.internalNodes) :=
    local_rank hx.1.1 (spanning_cut_rows_injective G hx hpositive F hfull)
      (L:=L) (fun _ h => Finset.mem_union_left _ h) hA (markedSingletons ∅) hdis hbase
      (by simp [markedSingletons]) (by
        have hh := L.internal_two_children (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
        simpa only [markedSingletons,Finset.image_empty,Finset.inter_empty,Finset.card_empty] using (show 0 < (L.children A).card by omega)) (by simp [markedSingletons])
  have hres := Finset.sum_le_sum hl
  have hm : ∀ A ∈ L.internalNodes, ((L.children A ∩ markedSingletons ∅).card : ℝ) = 0 :=
    by simp [markedSingletons]
  rw [Finset.sum_add_distrib,Finset.sum_eq_zero hm,add_zero,← Finset.mul_sum,← Nat.cast_sum,
    slack_sum hn S (Finset.filter_subset _ _) hbase,heq] at hres
  have hnet := total_net hs hx.1 hn root ∅
  rw [penalty,Finset.sum_empty] at hnet
  have hbound : Fintype.card E + (degreeSlackVertices G x).card + L.deficiency + 3 ≤
      2 * Fintype.card V := by omega
  have hb : (Fintype.card E : ℝ) + (degreeSlackVertices G x).card + (L.deficiency:ℝ) + 3 ≤
      2 * (Fintype.card V : ℝ) := by exact_mod_cast hbound
  unfold LaminarSystem.deficiency at hb
  linarith only [hb,hnet,hres]

theorem sparsity {G : Graph V E} (hs : G.IsSimple) {x : E → ℝ}
    (hx : x ∈ G.subtourPolytope.extremePoints ℝ) (hn : 3 ≤ Fintype.card V) :
    ((positiveSupport x).card : ℝ) + edgeSum x Finset.univ + 3 ≤ 3*(Fintype.card V : ℝ) := by
  have h := sparse_positive (restrict_simple G hs (positiveSupport x)) (positiveSupport_extreme G hx)
    (fun e => (Finset.mem_filter.mp e.property).2) hn
  rwa [Fintype.card_coe,positiveSupport_objective x hx.1.1] at h

end TSP.Charged
namespace TSP.MathlibInterface
variable {V : Type} [Fintype V] [DecidableEq V]
theorem extreme_support_plus_cost (G : SimpleGraph V) (hn : 3 ≤ Fintype.card V)
    (x : Edge G → ℝ) (hx : x ∈ ({y | SubtourFeasible G y} : Set (Edge G → ℝ)).extremePoints ℝ) :
    ((Finset.univ.filter (fun e => 0 < x e)).card : ℝ) + lpCost G x + 3 ≤
       3*(Fintype.card V : ℝ) := by
  have he : {y | SubtourFeasible G y} = (labelledGraph G).subtourPolytope :=
    Set.ext (fun y => subtourFeasible_iff G y)
  rw [he] at hx
  exact Charged.sparsity (labelledGraph_simple G) hx hn

#print axioms extreme_support_plus_cost
end TSP.MathlibInterface
