import TSP.LinkPacking
namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
set_option maxHeartbeats 1600000

theorem clipped_scalar (k : ℕ) (hk : 1 ≤ k) {q o g : ℝ} (ho : 0 ≤ o) (hg : 0 ≤ g)
    (hm : 2-q-g ≤ k*(q+57/100*o)) :
    (560/519)*(415/2*(1-q-o-g)-704/5)+24*(1-q)-(20720/519)*(q+g) ≤ 4*((k:ℝ)+1) := by
  have hr : 0 ≤ ((k:ℝ)+1-12)*(519*((k:ℝ)+1)-6224) := by
    by_cases h : k < 11
    · have hl : (k:ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hl : (11:ℝ) ≤ k := by exact_mod_cast (show 11 ≤ k by omega)
      exact mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  nlinarith only [hr,hm,ho,hg,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) ho,
    mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ k by exact_mod_cast hk) hg]

theorem leaf_scalar {v F g : ℝ} (hv : 0 < v) (hg : 0 ≤ g)
    (htent : v*(F+84*g) ≤ 667/10*v-415) :
    F+84*g+61/5+(41/519)*F ≤ 4*v := by
  apply le_of_mul_le_mul_left _ hv
  nlinarith only [htent, hv, mul_nonneg hv.le hg, sq_nonneg (4*v-218419/5190)]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
variable (G : Graph V E) (x : E → ℝ) (hs : G.IsSimple) (hc : G.Connected) (r : V)
local notation "d" => scoredDFS G x hs hc r

theorem clipped_graph (hx : G.SubtourFeasible x) (hb : ∀ e, x e ≤ 1)
    {x₀ z : E → ℝ} (pr : Projection d x₀ x z) (C : Cover d x z)
    (i : (d).tree.Child) (hi : i ∈ C.matching) (hsco : ScoredStar d x i)
    (hn : 2 ≤ Fintype.card V) :
    (560/519)*linkValue d x i + 24*(1-x ((d).treeEdge i)) -
      (20720/519)*(2-edgeSum z ((d).backGroup i)) ≤ 4*(backs d i+1) := by
  have he := fixed_projected_excess_eq d hs x z hx hn (allFullOverrideTargets d x) pr.mass i
  have hp := (mem_filter.mp (C.link_subset hi)).2.2.1
  have ha : edgeSum z ((d).backGroup i) = 1+survivingExcess d x i := by
    rcases max_choice (edgeSum z ((d).backGroup i)-1) 0 with hj|hj <;> linarith
  have ht : ScoredParameters.coefficient ((d).backGroup i).card ≤ 57/100 := by
    unfold ScoredParameters.coefficient
    split_ifs <;> norm_num
  have ho : 0 ≤ outgoingBackMass d x i := sum_nonneg fun e _ => hx.1 e
  have hm := sum_le_sum (s:=(d).backGroup i) fun e he => (pr.box e).2.trans
    ((scoredDFS_back_le_benchmark G x hs hc r hx.1 hb i hsco e (mem_sdiff.mp he).1).trans
    (ScoredParameters.benchmark_le_uncapped.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht ho))))
  rw [sum_const,nsmul_eq_mul] at hm
  let g := 1-x ((d).treeEdge i)-survivingExcess d x i
  have hg : 0 ≤ g := sub_nonneg.mpr (survivingExcess_bounds d hs hx hb i).2
  have hxg : 2-x ((d).treeEdge i)-g = ∑ e ∈ (d).backGroup i, z e := by
    unfold g
    unfold edgeSum at ha
    linarith only [ha]
  have hu := clipped_scalar ((d).backGroup i).card (by have h := hsco.2.1; omega) ho hg (hxg.le.trans hm)
  unfold g at hu
  unfold linkValue priceP priceQ backs
  linarith only [hu,ha]
#print axioms clipped_graph
end TSP.Charged
