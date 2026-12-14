import TSP.RowProof
namespace TSP.Improvements20261105
set_option autoImplicit false
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Classical
open scoped BigOperators

def AllGeneralPairPayments : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
    (G : Graph V E) (x₀ x z : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (root : V)
    (K : GeneralPairPaymentContext G x₀ x z hs hc root), K.PairPayments G x₀ x z hs hc root

open TSP.Charged
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem local_of_arithmetic (gst : AllGeneralPairPayments) (δ : ℝ)
    (hδ : 0 ≤ δ) (hr : Arithmetic δ) : LocalEstimate δ := by
  intro V E _ _ _ _ G x₀ x z hs hc root K p hp
  let d := scoredDFS G x hs hc root
  by_cases hpos : 0 < linkValue d x p.1.1
  · exact K.from_numeric G x₀ x z hs hc root δ p hp hpos
      (K.of_arithmetic G x₀ x z hs hc root δ hr p hp hpos)
  have hbase := gst V E G x₀ x z hs hc root K p hp
  have hd := K.local_pair_data G x₀ x z hs hc root p hp
  have hn : 2 ≤ Fintype.card V := by have := K.hc.1; omega
  have hf : flag d x₀ z p.1.1 = (originalMatchingBadLabel d x₀ p.1.1 : ℝ) := by
    unfold flag marked originalMatchingBadLabel
    have hu : 1 < edgeSum z (d.backGroup p.1.1) := hd.source_positive
    simp only [hu,true_and]
    split_ifs <;> simp_all only [Nat.cast_zero,Nat.cast_one,not_true_eq_false,not_false_eq_true]
  have hv : 0 ≤ flag d x₀ z p.2.1 := by unfold flag; split <;> norm_num
  have href : 0 ≤ refund d x z K.a (fixedCriticalHeads d x z (generalEligibleHeads d x))
      (generalRawCriticalHeads d x z K.a) p.1.1 := by
    unfold refund
    split
    · exact sub_nonneg.mpr (sharp_discount d x z _ _ _
        ((fixed_projection_star_pack d hs K.hx K.hcap hn _ K.hprojection p.1.1).trans
          (sub_le_self _ (K.hx.1 _))))
    · exact le_rfl
  have hsum : 0 ≤ δ * (((d.backGroup p.1.1).card : ℝ)+(d.backGroup p.2.1).card) := by positivity
  unfold GeneralPairPaymentContext.Augmented fee weight
  rw [max_eq_right (le_of_not_gt hpos), hf]
  dsimp only [d] at hv href hsum
  linarith only [hbase,hv,href,hsum]
end TSP.Improvements20261105
