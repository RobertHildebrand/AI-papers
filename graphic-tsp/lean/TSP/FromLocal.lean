import TSP.Robust
import TSP.BudgetFromInternal
import TSP.Improvements20261105.GeneralContextLocalPayment
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x₀ x z : E → ℝ) (hs : G.IsSimple) (hconnected : G.Connected) (root : V)
section
local notation "d" => scoredDFS G x hs hconnected root


open TSP.Charged
set_option maxHeartbeats 7000000
def GeneralPairPaymentContext.Augmented (δ : ℝ)
    (K : GeneralPairPaymentContext G x₀ x z hs hconnected root)
    (p : (d).StarIndex × (d).StarIndex) : Prop :=
    currentSelectedHeadCost d x z K.C K.owner K.rootStar K.R (generalEligibleHeads d x)
        (generalRawCriticalHeads d x z K.a) K.a.head p.1+
      currentSelectedHeadCost d x z K.C K.owner K.rootStar K.R (generalEligibleHeads d x)
        (generalRawCriticalHeads d x z K.a) K.a.head p.2-
      24*retainedSelectedResidual d x z K.a.head p.2+
      24*extendedResidualIncomingDebt d x z K.a.head
        (K.a.internalUnmatchedHeads d (fixedGatePlan d x) x z K.C)
        (K.a.internalMatchingTargets d (fixedGatePlan d x) x z K.C) p.1 + fee d x p ≤
    refund d x z K.a (fixedCriticalHeads d x z (generalEligibleHeads d x))
        (generalRawCriticalHeads d x z K.a) p.1.1 + (4+δ)*((((d).backGroup p.1.1).card : ℝ)+((d).backGroup p.2.1).card)+
      2*(flag d x₀ z p.1.1 + flag d x₀ z p.2.1)+
      (162/19)*(matchingPairCreditIndicator d K.a.head p : ℝ)


def LocalEstimate (δ : ℝ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
    (G : Graph V E) (x₀ x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
    (K : GeneralPairPaymentContext G x₀ x z hs hc root),
    ∀ p ∈ K.a.internalMatchingPairs (scoredDFS G x hs hc root)
         (fixedGatePlan (scoredDFS G x hs hc root) x) x z K.C, K.Augmented G x₀ x z hs hc root δ p

theorem GeneralPairPaymentContext.aggregated
    (K : GeneralPairPaymentContext G x₀ x z hs hconnected root)
    (pr : Projection d x₀ x z) (ho₀ : edgeSum x₀ Finset.univ = G.subtourLP)
    (hopt : edgeSum x Finset.univ = G.subtourLP)
    (δ : ℝ) (hδ : 0 ≤ δ) (h : LocalEstimate δ) :
    actualCost d K.C K.owner K.rootStar K.R K.m K.a ≤ allowance d x₀ K.C + δ*G.subtourLP := by
  have hn : 2 ≤ Fintype.card V := by have hh := K.hc.1; omega
  have heligible : ∀ s ∈ generalEligibleHeads d x, ScoredStar d x s :=
    fun _ hs => (Finset.mem_filter.mp hs).2
  have heligibleAll : ∀ s, ScoredStar d x s → s ∈ generalEligibleHeads d x :=
    fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ s,hs⟩
  have hTS : generalRawCriticalHeads d x z K.a ⊆ fixedCriticalHeads d x z (generalEligibleHeads d x) :=
    Finset.filter_subset _ _
  have hT : ∀ s ∈ generalRawCriticalHeads d x z K.a,
      2 ≤ (K.a.componentHeads d (fixedGatePlan d x) (K.a.headComponent d (fixedGatePlan d x) s)).card :=
    fun _ hs => (Finset.mem_filter.mp hs).2
  have hm0 : ∀ i ∈ fixedZeroTerminalHeads d x, 0 ≤ K.m i := fun i hi =>
    K.hmU i (Finset.mem_union_left _ (fixedZeroTerminalHeads_subset_projected d x z K.hzx hi))
  have hm := original_zero_guard_payment_retained d x z K.hzx K.Q K.m K.hmprojected
  exact budget_from_internal G x z hs hconnected root
    (generalEligibleHeads d x) K.hc x₀ K.hx₀ K.hpositive K.t K.ht K.f K.hf K.hb K.a K.ha K.hcan
    K.hx K.hcap K.hz K.hzx heligible heligibleAll (generalRawCriticalHeads d x z K.a) hTS hT hn
    K.hprojection K.C K.owner K.ho K.rootStar K.hrootStar K.R K.Q K.hQ K.hrep K.hbacks
    K.m hm0 hm K.hmprojected K.hguarded K.hconn K.hloss K.hmpositive K.hconnectors K.hterminal
    K.hdom K.hmU pr ho₀ hopt δ hδ (h V E G x₀ x z hs hconnected root K)
end
open Finset TSP.Charged
set_option maxHeartbeats 7000000
def ScalarBound (δ : ℝ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
      (G : Graph V E), ∀ (hs : G.IsSimple) (hc : IsTwoVertexConnected G),
      (¬ ∀ v, G.intDegree Finset.univ v = 2) →
      ∀ x₀ x : E → ℝ, x₀ ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x₀ e) →
        edgeSum x₀ univ = G.subtourLP → ∀ (hx : G.SubtourFeasible x),
        (∀ e, 0 < x e ∧ x e ≤ 1) → edgeSum x univ = G.subtourLP →
        (∀ e, min (x₀ e) 1 ≤ x e) → ∃ r : V,
        let d := scoredDFS G x hs hc.2.1 r
        ∀ z, Projection d x₀ x z → ∀ (C : Cover d x z) (owner : E → Option d.StarIndex)
          (rootStar : d.StarIndex) (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ)
          (a : GatedDrops d) (hn : 2 ≤ Fintype.card V) (hb : ∀ e, x e ≤ 1),
          ValidOwner d.stars owner → d.centers rootStar = d.tree.root →
          Simultaneous d hx hn hb C owner rootStar Y R Z m a →
          actualCost d C owner rootStar R m a ≤ allowance d x₀ C + δ*G.subtourLP


theorem assemble (δ : ℝ) (hδ : 0 ≤ δ) (h : LocalEstimate δ) : ScalarBound δ := by
  intro V E _ _ _ _ G hs hc _ x₀ x hx₀ hpositive ho₀ hx hbox hopt hdom
  obtain ⟨root⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by have := hc.1; omega)
  refine ⟨root,?_⟩
  intro d z pr C owner rootStar Q R Z m a hn hcap ho hrootStar data
  obtain ⟨hA,hQ,hR,hZ,hrep,hbacks,hconnectors,hconn,ha,hflow,hmU,hmprojected,
    hmpositive,hsave,hloss,hguarded,hterminal,hZN,hcost⟩ := data
  let A := currentGuardedP d x z C owner rootStar
  let U := pqConnectorArm d x (415/2) (704/5) A R
  let W := pqDeficitArm d x (415/2) (704/5) A R
  let t := extendStarValue d (fun i => (max (U i) (W i)-W i)/48)
  have ht : ∀ v, 0 ≤ t v := by
    intro v
    dsimp only [t,extendStarValue]
    split_ifs
    · exact div_nonneg (sub_nonneg.mpr (le_max_right _ _)) (by norm_num)
    · exact le_rfl
  obtain ⟨f,hf,hb,hcan⟩ := hflow
  let K : GeneralPairPaymentContext G x₀ x z hs hc.2.1 root := {
    hc := hc, hx₀ := hx₀, hpositive := hpositive, hx := hx, hcap := hcap, hdom := hdom,
    hz := fun e => (pr.box e).1, hzx := fun e => (pr.box e).2, htree := pr.tree,
    hprojection := pr.mass, hparts := pr.parts, C := C, owner := owner, ho := ho,
    rootStar := rootStar, hrootStar := hrootStar, Q := Q, R := R, Z := Z,
    hQ := hQ, hR := hR, hZ := hZ, hrep := hrep, hbacks := hbacks,
    hconnectors := hconnectors, hconn := hconn, a := a, ha := ha, t := t, ht := ht,
    f := f, hf := hf, hb := hb, hcan := hcan, m := m, hmU := hmU,
    hmprojected := hmprojected, hmpositive := hmpositive, hsave := hsave, hloss := hloss,
    hguarded := hguarded, hterminal := hterminal, hZN := hZN, hcost := hcost }
  exact K.aggregated G x₀ x z hs hc.2.1 root pr ho₀ hopt δ hδ h


theorem exact_roles (h : LocalEstimate 0) : RoleEstimate := by
  intro V E _ _ _ _ G hs hc hd x₀ x hx₀ hpositive ho₀ hx hbox hopt hdom
  obtain ⟨root, hroot⟩ := assemble 0 le_rfl h V E G hs hc hd x₀ x hx₀ hpositive ho₀ hx hbox hopt hdom
  refine ⟨root,?_⟩
  intro d z pr C owner rootStar Q R Z m a hn hcap ho hrootStar data
  apply (paid_iff d C _).mpr
  simpa only [zero_mul,add_zero] using! hroot z pr C owner rootStar Q R Z m a hn hcap ho hrootStar data

theorem relaxed_roles (h : LocalEstimate (1/60)) : RelaxedEstimate := by
  intro V E _ _ _ _ G hs hc hd x₀ x hx₀ hpositive ho₀ hx hbox hopt hdom
  obtain ⟨root, hroot⟩ := assemble (1/60) (by norm_num) h V E G hs hc hd x₀ x hx₀ hpositive ho₀ hx hbox hopt hdom
  refine ⟨root,?_⟩
  intro d z pr C owner rootStar Q R Z m a hn hcap ho hrootStar data
  have hu := hroot z pr C owner rootStar Q R Z m a hn hcap ho hrootStar data
  have hp := scoredDFS_unit_priority G x hs hc.2.1 root hcap
  have hr := pair_rank d hs hx₀ hpositive hx hcap hdom hc.1 hp pr C C.matching (Subset.refl _)
  rw [ho₀] at hr
  have hS : 0 ≤ rankSlack d x₀ C := sub_nonneg.mpr hr
  unfold Charged.residual
  linarith only [hu,hS,over_nonneg d x,rebate_nonneg d hs hx hcap C]
end TSP.Improvements20261105
