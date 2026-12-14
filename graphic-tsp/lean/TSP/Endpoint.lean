import TSP.Concrete

namespace TSP.Charged
open Graph Chapter05 Chapter06 Improvements20261105 BetterAffine Classical
/-- Open tour and payment estimates, restricted to positive noncycle blocks.
    The scored search and the existence of the projection and cover are proved. -/
def Remaining : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [LinearOrder E]
      (G : Graph V E), ∀ (hs : G.IsSimple) (hc : IsTwoVertexConnected G),
      (¬ ∀ v, G.intDegree Finset.univ v = 2) →
      ∀ x₀ x : E → ℝ, x₀ ∈ G.subtourPolytope.extremePoints ℝ → (∀ e, 0 < x₀ e) →
        edgeSum x₀ Finset.univ = G.subtourLP → G.SubtourFeasible x →
        (∀ e, 0 < x e ∧ x e ≤ 1) → edgeSum x Finset.univ = G.subtourLP →
        (∀ e, min (x₀ e) 1 ≤ x e) →
        (Fintype.card E:ℝ) + G.subtourLP + 3 ≤ 3*(Fintype.card V:ℝ) →
        2*G.subtourLP + 3 ≤ 3*(Fintype.card V:ℝ) → ∃ r : V,
        let d := scoredDFS G x hs hc.2.1 r
        ∀ z, Projection d x₀ x z → ∀ C : Cover d x z,
          RawTwo d C ∧ (Hard d C → Nonempty (ThirdData d x₀ C))

set_option maxHeartbeats 3000000 in
theorem concrete_blocks (h : Remaining) : PositiveBlocks := by
  intro V E _ _ _ dec
  letI ord : LinearOrder E := LinearOrder.lift' (Fintype.equivFin E) (Fintype.equivFin E).injective
  have eqdec : dec = ord.toDecidableEq := Subsingleton.elim _ _
  subst dec
  intro G hs hc x₀ hext hpos ho
  by_cases hd : ∀ v, G.intDegree Finset.univ v = 2
  · exact cycle G hc.2.1 hc.1 hd
  obtain ⟨x,hx,hbox,hopt,hdom,_⟩ := dominating_capped_sparse_optimum G hs hc hext hpos ho
  have hsp := sparse_positive hs hext hpos hc.1
  rw [ho] at hsp
  have hle : G.subtourLP ≤ (Fintype.card E:ℝ) := by
    rw [← hopt]
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun e _ => (hbox e).2)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,edgeSum] using hh

  obtain ⟨r,hrest⟩ := h V E G hs hc hd x₀ x hext hpos ho hx hbox hopt hdom hsp (by linarith)
  let d := scoredDFS G x hs hc.2.1 r
  have hb := fun e => (hbox e).2
  have hp := scoredDFS_unit_priority G x hs hc.2.1 r hb
  have hw := winner_cap G x hs hc.2.1 r hx hb
  obtain ⟨z,Z,⟨C⟩⟩ := project_and_match d hs hx hb hdom (by have hn := hc.1; omega) hp
  obtain ⟨h2,h3⟩ := hrest z Z C
  exact concrete_block d hs hc hext hpos ho hx hb hopt hdom hsp hp hw Z C h2 h3

end TSP.Charged
namespace TSP.MathlibInterface
open Charged
variable {V : Type} [Fintype V] [DecidableEq V]

theorem affine_of_remaining (h : Remaining) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 3 ≤ Fintype.card V) :
    ∃ c : Edge G → ℕ, IsTour G c ∧ 425401*(tourLength G c:ℝ) ≤
      589484*subtourLP G - 1*(subtourLP G - Fintype.card V) - 331206 := by
  obtain ⟨c,ht,hlen⟩ := BetterAffine.connected (concrete_blocks h) (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) (by omega)
  refine ⟨c,(isTour_iff G c).mpr ht,?_⟩
  rw [tourLength_eq,subtourLP_eq]
  rw [BetterAffine.saving,if_neg (show Fintype.card V ≠ 2 by omega)] at hlen
  linarith only [hlen]

theorem ratio_of_remaining (h : Remaining) (G : SimpleGraph V) (hc : G.Connected)
    (hn : 2 ≤ Fintype.card V) : (tsp G:ℝ) / subtourLP G ≤ 589484/425401 := by
  obtain ⟨c,ht,hlen⟩ := BetterAffine.connected (concrete_blocks h) (labelledGraph G)
    (labelledGraph_simple G) ((labelledGraph_connected G).mpr hc) hn
  have hlen' : (tourLength G c:ℝ) ≤ 589484/425401 * subtourLP G := by
    rw [tourLength_eq]
    rw [← subtourLP_eq] at hlen
    have hs : 0 ≤ BetterAffine.saving (Fintype.card V) := by
      unfold BetterAffine.saving; split <;> norm_num
    linarith only [hs,hlen,subtourLP_ge_card G hc hn]
  exact (div_le_iff₀ (subtourLP_pos G hc hn)).mpr
    ((Nat.cast_le.mpr (tsp_le_tour G ((isTour_iff G c).mpr ht))).trans hlen')

#print axioms TSP.BetterAffine.connected
#print axioms TSP.Charged.concrete_block
#print axioms TSP.Charged.concrete_blocks
#print axioms affine_of_remaining
#print axioms ratio_of_remaining
end TSP.MathlibInterface

namespace TSP.Charged
open Graph Chapter05 Chapter06 Chapter10 Improvements20261105 Finset Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G) {x₀ x z : E → ℝ}

/-- Bound the ramp by the counts of active edges on each side of a unit
    partition. This applies also when the number of backs is odd. -/
theorem partition_ramp (hs : G.IsSimple) (Z : Projection d x₀ x z)
    (v : d.tree.Child) (hv : 1 < edgeSum z (d.backGroup v))
    (hp : PartitionableVertex G x₀ (d.tree.parent v))
    (A N q μ : ℝ) (hm : 0 ≤ μ) (hA : edgeSum z (d.backGroup v) ≤ A)
    (hN : ∀ e ∈ d.backGroup v, z e ≤ N) (hq : q ≤ x (d.treeEdge v)) :
    ∃ i j : ℕ, i+j ≤ (d.backGroup v).card ∧
      (∑ e ∈ d.backGroup v, max 0 ((1+2*μ)*z e-μ)) ≤
        (1+2*μ)*min A (min (i*N) (1-q) + min (j*N) 1) - (i+j:ℕ)*μ := by
  let B := d.backGroup v
  let e := d.treeEdge v
  let U := G.cut {d.tree.parent v}
  have hg : insert e B ⊆ U := by
    rw [← d.group_eq_insert_backGroup]
    exact group_subset_center_cut d hs v
  have hU : e ∈ U := hg (mem_insert_self _ _)
  have hBU : B ⊆ U := fun _ ha => hg (mem_insert_of_mem ha)
  have hparts : ∃ F : Finset E, e ∈ F ∧ edgeSum z F ≤ 1 ∧ edgeSum z (U \ F) ≤ 1 := by
    obtain ⟨F,hF,h1,h2⟩ := Z.parts v hv hp
    by_cases he : e ∈ F
    · exact ⟨F,he,h1,h2⟩
    refine ⟨U \ F,mem_sdiff.mpr ⟨hU,he⟩,h2,?_⟩
    have hsub : U \ (U \ F) ⊆ F := by
      intro a ha
      exact by_contra fun h => (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,h⟩)
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => (Z.box a).1)).trans h1
  obtain ⟨F,he,h1,h2⟩ := hparts
  let f := fun a => (1+2*μ)*z a-μ
  let S := B.filter (fun a => 0 < f a)
  let L := S ∩ F
  let R := S \ L
  have hsB : S ⊆ B := filter_subset _ _
  have hl : L ⊆ S := inter_subset_left
  have hr : R ⊆ S := sdiff_subset
  have hsum : edgeSum z L + edgeSum z R = edgeSum z S :=
    (add_comm _ _).trans (sum_sdiff hl)
  have hcard : L.card + R.card = S.card :=
    (add_comm _ _).trans (card_sdiff_add_card_eq_card hl)
  have hu (P : Finset E) (hP : P ⊆ S) : edgeSum z P ≤ P.card*N := by
    simpa only [edgeSum,sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=P) (fun a ha => hN a (hsB (hP ha)))
  have hL : edgeSum z L ≤ 1-q := by
    have hsub : insert e L ⊆ F := insert_subset he inter_subset_right
    have hb : e ∉ B := by simp [e,B,DFSData.backGroup]
    have hh := (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => (Z.box a).1)).trans h1
    rw [sum_insert (show e ∉ L from fun h => hb (hsB (hl h)))] at hh
    have ht : q ≤ z e := by unfold e; rw [Z.tree]; exact hq
    unfold edgeSum
    linarith only [hh,ht]
  have hR : edgeSum z R ≤ 1 := by
    have hsub : R ⊆ U \ F := fun a ha => mem_sdiff.mpr
      ⟨hBU (hsB (hr ha)),fun h => (mem_sdiff.mp ha).2 (mem_inter.mpr ⟨hr ha,h⟩)⟩
    exact (sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ => (Z.box a).1)).trans h2
  have hmass := le_min ((sum_le_sum_of_subset_of_nonneg hsB (fun a _ _ => (Z.box a).1)).trans hA)
    (hsum ▸ add_le_add (le_min (hu L hl) hL) (le_min (hu R hr) hR) :
      edgeSum z S ≤ min (L.card*N) (1-q) + min (R.card*N) 1)
  refine ⟨L.card,R.card,hcard.le.trans (card_le_card hsB),?_⟩
  have hid : (∑ a ∈ B, max 0 (f a)) = ∑ a ∈ S, f a := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    split
    · exact max_eq_right (by assumption : 0 < f a).le
    · exact max_eq_left (by linarith)
  rw [hid,hcard]
  unfold f
  rw [sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hmass (by linarith)) le_rfl
end TSP.Charged
