import TSP.LinkPacking

namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

def marked (x₀ z : E → ℝ) (i : d.tree.Child) : Prop :=
  1 < edgeSum z (d.backGroup i) ∧ ¬PartitionableVertex G x₀ (d.tree.parent i)
noncomputable def flag (x₀ z : E → ℝ) (i : d.tree.Child) : ℝ := if marked d x₀ z i then 1 else 0

theorem pair_rank (hs : G.IsSimple) (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e) (hn : 3 ≤ Fintype.card V)
    (hp : ∀ v : d.tree.Child, ∀ e ∈ d.group v, x e = 1 → x (d.treeEdge v) = 1)
    (Z : Projection d x₀ x z) (C : Cover d x z) (J : Finset d.tree.Child) (hJ : J ⊆ C.matching) :
    2*(d.backEdges.card:ℝ) + (∑ i ∈ J, (flag d x₀ z i + flag d x₀ z (unaryNext d i))) +
      2*(edgeSum x₀ univ - (Fintype.card V:ℝ)) - allOverage d x + 4 ≤ 2*(Fintype.card V:ℝ) := by
  have hloop (i) (hi : i ∈ J) : id i ≠ unaryNext d i := by
    intro h
    have hd := d.tree.parent_depth (unaryNext d i) (unaryNext d i).2
    change i = unaryNext d i at h
    rw [projectionLinks_parent d x i (C.link_subset (hJ hi)),← h] at hd
    omega
  have he := matching_endpoint_sum id (unaryNext d) J hloop
    (fun i hi j hj => C.matching_endpoints i (hJ hi) j (hJ hj)) (flag d x₀ z)
  simp only [id_eq] at he
  rw [← he]
  simp only [flag, ← sum_filter, sum_const,nsmul_eq_mul,mul_one]
  have hid : (d.backEdges.card:ℝ) + Fintype.card V = (Fintype.card E : ℝ) + 1 := by
    exact_mod_cast back_edges_card_identity d
  rw [show (d.backEdges.card:ℝ) = (Fintype.card E:ℝ)-Fintype.card V+1 by linarith only [hid]]
  apply marked_rank d hs hext hpos hx hcap hdom hn hp
  intro v hv
  obtain ⟨hv,hm,hb⟩ := mem_filter.mp hv
  rw [Z.mass] at hm
  refine ⟨(fixed_projected_positive_iff d hs hx (by omega) _ v).mp hm,?_,hb⟩
  rcases mem_union.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (C.link_subset (hJ hi))).2.1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [projectionLinks_parent d x i (C.link_subset (hJ hi))]
    exact i.2
#print axioms pair_rank
end TSP.Charged
