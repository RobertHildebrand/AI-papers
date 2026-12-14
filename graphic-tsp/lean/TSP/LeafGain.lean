import TSP.PhysicalThree
import TSP.Clipped
import TSP.Improvements20261105.ProjectedNonfrozenPairCost
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 2500000
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

noncomputable def partCost (C : Cover d x z) (owner : E → Option d.StarIndex)
    (rootStar : d.StarIndex) (R : E ⊕ d.StarIndex → ℝ) (a : GatedDrops d) (i : d.StarIndex) :=
  let A := currentGuardedP d x z C owner rootStar
  jointHeadTerm (pqConnectorArm d x (415/2) (704/5) A R i)
    (pqDeficitArm d x (415/2) (704/5) A R i) (a.head i.1 : ℝ)-
    (415/2 : ℝ)*fixedProjectionCharge d x (allFullOverrideTargets d x) i.1

theorem leaf_gain (hs : G.IsSimple) (hx : G.SubtourFeasible x) (hn : 2 ≤ Fintype.card V)
    (hb : ∀ e, x e ≤ 1) (pr : Projection d x₀ x z) (hw : Winner d x)
    (owner : E → Option d.StarIndex) (hv : ValidOwner d.stars owner)
    (root : d.StarIndex) (hr : d.centers root = d.tree.root)
    (C : Cover d x z) (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ) (a : GatedDrops d)
    (data : Simultaneous d hx hn hb C owner root Y R Z m a)
    (i j : d.StarIndex) (hi : i.1 ∈ C.matching) (hj : j.1 = unaryNext d i.1)
    (hp : 0 < linkValue d x i.1) :
    partCost d C owner root R a i + partCost d C owner root R a j +
      24*(1-x (d.treeEdge i.1)-survivingExcess d x i.1)+61/5+
      (41/519)*linkValue d x i.1 ≤ 4*(backs d i.1 + backs d j.1) := by
  obtain ⟨_,_,_,_,hrep,hbacks,hconn,hR,ha,_,_,_,_,_,hloss,hzero,hterm,_,_⟩ := data
  have hY : FixedQConnectorValues d x hx hn hb Y := by
    constructor
    · intro l; rw [← hconn]; exact hR.1 l
    · intro l hl; rw [← hconn]; exact hR.2 l hl
  let g := 1-x (d.treeEdge i.1)-survivingExcess d x i.1
  have hiL := C.link_subset hi
  have hvp := (mem_filter.mp hiL).2.2.1
  have hq := hx.1 (d.treeEdge i.1)
  have hη : 0 ≤ degreeExcess G x (d.tree.parent i.1) := by
    apply sub_nonneg.mpr
    exact hx.2 _ (singleton_nonempty _) ⟨d.tree.root,mem_compl.mpr (by
      simpa [eq_comm] using (mem_filter.mp hiL).2.1)⟩
  have he : survivingExcess d x i.1 = edgeSum x (d.backGroup i.1)-1-degreeExcess G x (d.tree.parent i.1) :=
    max_eq_left ((lt_max_iff.mp hvp).resolve_right (lt_irrefl _)).le
  have hg : 0 ≤ g := sub_nonneg.mpr (survivingExcess_bounds d hs hx hb i.1).2
  have ht : (6:ℝ) ≤ backs d i.1 := by unfold backs; exact_mod_cast positive_needs_six d hs hx hb hw _ hiL hp
  have ho : 0 ≤ outgoingBackMass d x i.1 := sum_nonneg fun e _ => hx.1 e
  have hnf : ¬HSourceFrozen d x z C i.1 := by
    rintro ⟨v,hh,hparent,_⟩
    have hv := surviving_incoming_complement d hs x hx _ v hparent hvp
    have h13 := (mem_filter.mp hh).2
    unfold linkValue priceP priceQ at hp
    linarith only [hv,h13,hp,ho,hq]
  have hcost := current_projected_nonfrozen_pair_cost d hs x z hx hn hb pr.mass C owner hv root hr Y R hY hR hrep hbacks hloss hterm hzero i j hi hj hnf
  have hmass := sum_le_sum (s:=d.backGroup i.1) fun e he => hw i.1 e (mem_sdiff.mp he).1
  rw [sum_const,nsmul_eq_mul] at hmass
  change edgeSum x (d.backGroup i.1) ≤ backs d i.1 * (x (d.treeEdge i.1)+outgoingBackMass d x i.1) at hmass
  have htnt : (backs d i.1+1)*(linkValue d x i.1+84*g) ≤ 667/10*(backs d i.1+1)-415 := by
    have hm := mul_le_mul_of_nonneg_right ht hg
    unfold linkValue priceP priceQ g
    unfold g at hm hg
    linarith only [hmass,hη,he,hm,hg,ho,congrArg (fun z : ℝ => backs d i.1*z) he]
  have hl := leaf_scalar (by linarith : 0 < backs d i.1+1) hg htnt
  have hrb := receiver_back d hs hb pr C i.1 hi
  rw [← hj] at hrb
  have hu (k : d.StarIndex) := jointHeadTerm_le_max
    (pqConnectorArm d x (415/2) (704/5) (currentGuardedP d x z C owner root) R k)
    (pqDeficitArm d x (415/2) (704/5) (currentGuardedP d x z C owner root) R k)
    (a.head k.1) (by exact_mod_cast ha.head_nonneg k.1)
  unfold g at hl
  unfold linkValue priceP priceQ at hl ⊢
  simp only [partCost]
  linarith only [hl,hrb,hu i,hu j,hcost]
#print axioms leaf_gain
end TSP.Charged
