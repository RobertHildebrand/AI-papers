import TSP.Chapter10.LoopCompletion
import TSP.Chapter02.EdmondsJohnsonProved
import TSP.Concrete

/- The objective formula follows the GST proof of physicalPQZ_accounting.
   Here we mix two points, with a free upper envelope on the active stars. -/
namespace TSP.Charged
open Graph Chapter02 Chapter03 Chapter04 Chapter05 Chapter06 Chapter08 Chapter10 Improvements20261105 Classical Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x z : E → ℝ}

noncomputable def blend {I : Type} (A Y : I → ℝ) (i : I) : ℝ :=
  (6225/9041)*A i + (2816/9041)*Y i

theorem blend_sum {I : Type} (A Y : I → ℝ) (S : Finset I) :
    edgeSum (blend A Y) S = (6225/9041)*edgeSum A S + (2816/9041)*edgeSum Y S := by
  simp only [blend, edgeSum, sum_add_distrib, ← mul_sum]

theorem active_envelope (C : Cover d x z) :
    (∑ i : d.StarIndex, envelope d C i.1) = ∑ i, envelope d C i := by
  have he := Finset.sum_subtype (p := fun v : d.tree.Child => (d.backGroup v).Nonempty)
    (F := inferInstanceAs (Fintype d.StarIndex))
    (univ.filter (fun v : d.tree.Child => (d.backGroup v).Nonempty))
    (by intro v; simp) (envelope d C)
  rw [← he]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro v _ hv
  have hn : ¬(d.backGroup v).Nonempty := by simpa using hv
  simp [envelope, hn]

theorem two_rounding (hs : G.IsSimple) (ho : edgeSum x univ = G.subtourLP)
    (C : Cover d x z) (owner : E → Option d.StarIndex) (hv : ValidOwner d.stars owner)
    (A Y : E ⊕ d.StarIndex → ℝ)
    (hA : A ∈ projectedFrameworkTwo G d.centers owner)
    (hY : Y ∈ projectedFrameworkTwo G d.centers owner)
    (ha : edgeSum A (nonremovableRepresentatives d.stars) =
        ((univ \ removableEdges d.stars).card:ℝ)/3)
    (hy : edgeSum Y (nonremovableRepresentatives d.stars) =
        edgeSum x (univ \ removableEdges d.stars)/2)
    (hconn : ∀ i : d.StarIndex, (3*priceP/2)*(A (.inr i) - 1/3) +
      priceQ*(Y (.inr i) - edgeSum x (d.stars i)/2) ≤ envelope d C i.1)
    (hdef : ∀ i : d.StarIndex,
      (3*priceP/2)*((d.stars i).card - 1 - edgeSum A (starRepresentatives d.stars i) - 1/3) +
      priceQ*((d.stars i).card - 1 - edgeSum Y (starRepresentatives d.stars i) -
        edgeSum x (d.stars i)/2) ≤ envelope d C i.1) : RawTwo d C := by
  have hconv : Convex ℝ (projectedFrameworkTwo G d.centers owner) := by
    rw [projectedFrameworkTwo_eq_oddJoinPolytope]
    exact convex_convexHull ℝ _
  have hmix : blend A Y ∈ projectedFrameworkTwo G d.centers owner :=
    hconv hA hY (by norm_num : (0:ℝ) ≤ 6225/9041) (by norm_num : (0:ℝ) ≤ 2816/9041) (by norm_num)
  have hcompleted := completeRewardLoops_feasible edmondsJohnson_proved G d.stars d.centers owner hs
    d.dfs_removable_system hv hmix
  have ht := frameworkTwo_tsp_bound G d.stars d.centers owner hs d.dfs_removable_system hv hcompleted
  change (G.tsp:ℝ) ≤ certificate d.stars (completeRewardLoops d.stars (blend A Y)) at ht
  rw [dfs_completed_certificate,blend_sum,ha,hy] at ht
  have hl (i : d.StarIndex) :
      (9041/20)*max (blend A Y (.inr i))
        ((d.stars i).card-1-edgeSum (blend A Y) (starRepresentatives d.stars i)) ≤
      priceP/2 + (priceQ/2)*edgeSum x (d.stars i) + envelope d C i.1 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 9041/20),blend_sum]
    have h1 := hconn i
    have h2 := hdef i
    unfold priceP priceQ at h1 h2 ⊢
    unfold blend
    apply max_le <;> linarith only [h1,h2]
  have hsum := sum_le_sum (s:=univ) fun i _ => hl i
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,
    active_envelope] at hsum
  have hmass : edgeSum x (univ \ removableEdges d.stars) + (∑ i, edgeSum x (d.stars i)) =
      G.subtourLP := by
    rw [← ho]
    have he : edgeSum x (removableEdges d.stars) = ∑ i, edgeSum x (d.stars i) :=
      sum_biUnion (fun i _ j _ hij => d.dfs_removable_system.2.1 i j hij)
    rw [← he]
    exact sum_sdiff (subset_univ _)
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨d.tree.root⟩
  have hc := stars_plus_nonremovable d
  have hc' : (Fintype.card d.StarIndex:ℝ) + (univ \ removableEdges d.stars).card + 1 =
      (Fintype.card V:ℝ) := by
    exact_mod_cast (show Fintype.card d.StarIndex + (univ \ removableEdges d.stars).card + 1 =
      Fintype.card V by omega)
  unfold RawTwo
  unfold priceP priceQ at hsum ⊢
  linarith only [ht,hsum,hmass,hc']
end TSP.Charged
