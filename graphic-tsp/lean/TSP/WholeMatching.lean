import TSP.SharpRate

namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

noncomputable def labelSum (x₀ : E → ℝ) (C : Cover d x z) : ℝ :=
  ∑ i ∈ C.matching, (flag d x₀ z i + flag d x₀ z (unaryNext d i))

noncomputable def allowance (x₀ : E → ℝ) (C : Cover d x z) : ℝ :=
  priceP-4+(216+20720/519)*excess G-12*allOverage d x +
    4*(d.backEdges.card:ℝ)+2*labelSum d x₀ C-(41/519)*totalH d C

theorem paid_iff (C : Cover d x z) (W : ℝ) :
    Paid d x₀ C W ↔ W ≤ allowance d x₀ C := by
  unfold allowance labelSum totalH
  constructor
  · rintro ⟨J,hJ,u,hu,hpaid⟩
    have ha := sum_le_sum hpaid
    rw [sum_add_distrib, ← mul_sum,sum_add_distrib,← mul_sum,← mul_sum] at ha
    have hm := sum_sdiff (f:=weight d x) hJ
    have hf := sum_le_sum_of_subset_of_nonneg (f := fun i =>
      flag d x₀ z i + flag d x₀ z (unaryNext d i)) hJ (by
        intro i _ _; unfold flag; split_ifs <;> norm_num)
    linarith only [ha,hm,hu,hf]
  · intro ha
    refine ⟨C.matching, Subset.rfl, fun i =>
      4*(backs d i + backs d (unaryNext d i)) + 2*(flag d x₀ z i + flag d x₀ z (unaryNext d i)) -
        (41/519)*weight d x i, ?_, ?_⟩
    · simp only [Finset.sdiff_self, sum_empty, sum_sub_distrib, sum_add_distrib, ← mul_sum] at ha ⊢
      linarith only [ha]
    · intro i _
      exact le_of_eq (sub_add_cancel _ _)

noncomputable def rankSlack (x₀ : E → ℝ) (C : Cover d x z) : ℝ :=
  2*(Fintype.card V:ℝ) - (2*(d.backEdges.card:ℝ) + labelSum d x₀ C +
      2*excess G - allOverage d x + 4)

noncomputable def residual (x₀ : E → ℝ) (C : Cover d x z) (W : ℝ) : ℝ :=
  W - allowance d x₀ C - 2*rankSlack d x₀ C - 10*allOverage d x - (41/519)*rebateH d C

theorem residual_eq (C : Cover d x z) (W : ℝ) :
    residual d x₀ C W = W - (priceP + 4*((Fintype.card V:ℝ)-3)
      + (212+20720/519)*excess G - (41/519)*(totalH d C-rebateH d C)) := by
  unfold residual allowance rankSlack
  ring

set_option maxHeartbeats 3000000 in
theorem quantitative (hs : G.IsSimple) (hc : IsTwoVertexConnected G)
    (hext : x₀ ∈ G.subtourPolytope.extremePoints ℝ)
    (hpos : ∀ e, 0 < x₀ e) (ho : edgeSum x₀ univ = G.subtourLP)
    (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1) (hxopt : edgeSum x univ = G.subtourLP)
    (hdom : ∀ e, min (x₀ e) 1 ≤ x e)
    (hp : ∀ v : d.tree.Child, ∀ e ∈ d.group v, x e = 1 → x (d.treeEdge v) = 1)
    (pr : Projection d x₀ x z) (owner : E → Option d.StarIndex) (hv : ValidOwner d.stars owner)
    (root : d.StarIndex) (hr : d.centers root = d.tree.root) :
    ∃ (C : Cover d x z) (Y R Z : E ⊕ d.StarIndex → ℝ) (m : d.StarIndex → ℝ) (a : GatedDrops d),
      Simultaneous d hx (by have := hc.1; omega) hb C owner root Y R Z m a ∧
      0 ≤ rankSlack d x₀ C ∧
      72629*(G.tsp:ℝ) ≤ 100643*G.subtourLP-56547+
        (519/4)*residual d x₀ C (actualCost d C owner root R m a) := by
  have hn : 2 ≤ Fintype.card V := by have := hc.1; omega
  obtain ⟨C,Y,R,Z,m,a,hdata,hphys⟩ := physical_three d hs hc hx hn hb hxopt pr owner hv root hr
  refine ⟨C,Y,R,Z,m,a,hdata,?_,?_⟩
  · have hrank := pair_rank d hs hext hpos hx hb hdom hc.1 hp pr C C.matching Subset.rfl
    rw [ho] at hrank
    exact sub_nonneg.mpr hrank
  · have htwo := two_estimate d hs hc hx hb hxopt pr C (raw_two d hs hc hx hb hxopt pr C)
    rw [residual_eq]
    unfold priceP priceQ excess at hphys
    unfold excess at htwo
    unfold priceP excess
    linarith only [hphys,htwo]
end TSP.Charged
