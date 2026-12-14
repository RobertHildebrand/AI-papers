import TSP.Improvements20261105.UnaryCouponGeometry
import TSP.Improvements20261105.TotalCouponPayment
import TSP.Improvements20261105.FixedGateShape
import TSP.Improvements20261105.FixedProjectionIntegration
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-! Positive outgoing residuals have an actual headed unary receiver.
Their fixed projection identity gives both positive and zero-head fees. -/
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)

theorem basicOutgoingCoupon_le_q (x z : E → ℝ) (s : d.tree.Child) :
    basicOutgoingCoupon d x z s ≤ x (d.treeEdge s) := (min_le_left _ _).trans (min_le_left _ _)

theorem basicOutgoingCoupon_le_complement (x z : E → ℝ) (s : d.tree.Child) :
    basicOutgoingCoupon d x z s ≤ 1 - x (d.treeEdge s) := (min_le_left _ _).trans (min_le_right _ _)

theorem projected_residual_positive_complement (x z : E → ℝ) (s : d.tree.Child)
    (hpos : 0 < max (projectedOutgoingCoupon d x z s - outgoingBackMass d x s) 0) :
    x (d.treeEdge s) + outgoingBackMass d x s < 1 := by
  rw [projectedOutgoingCoupon_residual] at hpos
  have h := basicOutgoingCoupon_le_complement d x z s
  have hp : 0 < basicOutgoingCoupon d x z s - outgoingBackMass d x s := by
    rcases lt_max_iff.mp hpos with hh | hh
    · exact hh
    · exact (lt_irrefl _ hh).elim
  linarith

theorem unary_headless_no_residual (hs : G.IsSimple) (x z : E → ℝ)
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1)
    (s u : d.tree.Child) (hunary : childCount d s = 1) (hpar : d.tree.parent u = (s : V))
    (hu : ¬(d.backGroup u).Nonempty) :
    max (projectedOutgoingCoupon d x z s - outgoingBackMass d x s) 0 = 0 := by
  have hd := one_child_degree d hs x s u hunary hpar
  have hc := hx.2 {(s : V)} (Finset.singleton_nonempty _)
    ⟨d.tree.root, Finset.mem_compl.mpr (by simpa using s.2.symm)⟩
  rw [loopless_degree_eq_cut G hs.1] at hd
  have he : d.backGroup u = ∅ := Finset.not_nonempty_iff_eq_empty.mp hu
  rw [he] at hd
  simp only [edgeSum, Finset.sum_empty] at hd
  unfold edgeSum at hc
  have hq := hcap (d.treeEdge u)
  have hb := basicOutgoingCoupon_le_complement d x z s
  rw [projectedOutgoingCoupon_residual]
  apply max_eq_right
  linarith

theorem fixedGatePlan_positive_residual_receiver (hs : G.IsSimple) (x z : E → ℝ)
    (hx : G.SubtourFeasible x) (hcap : ∀ e, x e ≤ 1) (s : d.tree.Child)
    (hactive : (d.backGroup s).Nonempty)
    (hres : 0 < couponResidual d (fixedGatePlan d x) (fun b => x b.1) (projectedOutgoingCoupon d x z) s) :
    ∃! u : d.tree.Child, d.tree.parent u = (s : V) ∧ (d.backGroup u).Nonempty ∧ FullOverrideAt d x u := by
  have hk : (fixedGatePlan d x).kind s = .outgoing := by
    by_contra hn
    simp [couponResidual, hn] at hres
  rw [couponResidual, if_pos hk, tailBackMass_original] at hres
  have hunary := fixedGatePlan_active_outgoing_unary d hs x s hk hactive
  obtain ⟨u, hpar, huniq⟩ := unique_child_of_count_one d s hunary
  have hu : (d.backGroup u).Nonempty := by
    by_contra hn
    rw [unary_headless_no_residual d hs x z hx hcap s u hunary hpar hn] at hres
    exact lt_irrefl _ hres
  have hmatch := projected_residual_positive_complement d x z s hres
  refine ⟨u, ⟨hpar, hu, s, hpar, hunary, hmatch⟩, ?_⟩
  intro v hv
  exact huniq v hv.1

theorem projected_residual_receiver_bounds (hs : G.IsSimple) (x z : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (s u : d.tree.Child) (hunary : childCount d s = 1)
    (hpar : d.tree.parent u = (s : V)) (hmatch : x (d.treeEdge s) + outgoingBackMass d x s < 1)
    (hprojection : ∀ v, edgeSum z (d.backGroup v) = edgeSum x (d.backGroup v) - fixedRemoval d x (allFullOverrideTargets d x) v) :
    max (projectedOutgoingCoupon d x z s - outgoingBackMass d x s) 0 ≤
        min (2 - x (d.treeEdge u) - edgeSum z (d.backGroup u)) (1 / 2) ∧
    max (projectedOutgoingCoupon d x z s - outgoingBackMass d x s) 0 ≤
        max (x (d.treeEdge u) + edgeSum z (d.backGroup u) - 1) 0 := by
  have hu : u ∈ allFullOverrideTargets d x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hpar, hunary, hmatch⟩
  have hi := fixed_projection_target_identity d hs x z _ hprojection s u hpar hunary hmatch hu
  have hq := basicOutgoingCoupon_le_q d x z s
  have hc := basicOutgoingCoupon_le_complement d x z s
  have hh := basicOutgoingCoupon_half d x z s
  have ho : 0 ≤ outgoingBackMass d x s := Finset.sum_nonneg (fun e _ => hx e)
  have hqs := hx (d.treeEdge s)
  rw [projectedOutgoingCoupon_residual]
  constructor
  · apply le_min <;> apply max_le <;> linarith
  · apply max_le_max_right
    linarith

end TSP.Improvements20261105
