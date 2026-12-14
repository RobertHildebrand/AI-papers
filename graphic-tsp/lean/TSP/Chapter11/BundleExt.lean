import TSP.Chapter11.BundledCuts
import TSP.Chapter10.LPCoverage

/-! Exact cuts around a vertex together with selected DFS child subtrees. -/
namespace TSP.Chapter11
open Graph Chapter05 Chapter06 Chapter10
open scoped BigOperators
open Classical
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : Graph V E} (d : DFSData G)

noncomputable def subtreeBundle (S : Finset d.tree.Child) : Finset V :=
  S.biUnion (subtreeVertices d)

theorem child_subtrees_disjoint (v : V) {a b : d.tree.Child}
    (ha : a ∈ childSet d v) (hb : b ∈ childSet d v) (hne : a ≠ b) :
    Disjoint (subtreeVertices d a) (subtreeVertices d b) := by
  apply Finset.disjoint_left.mpr
  intro z hza hzb
  exact hne (d.tree.child_below_unique a b
    ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hza).2⟩
    ⟨(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hzb).2⟩)

theorem child_cuts_disjoint (v : V) {a b : d.tree.Child}
    (ha : a ∈ childSet d v) (hb : b ∈ childSet d v) (hne : a ≠ b) :
    Disjoint (G.cut (subtreeVertices d a)) (G.cut (subtreeVertices d b)) := by
  apply Finset.disjoint_left.mpr
  intro e hea heb
  exact Finset.disjoint_left.mp (child_subtrees_disjoint d v ha hb hne)
    ((mem_subtree_cut_iff d a e).mp hea).1 ((mem_subtree_cut_iff d b e).mp heb).1

theorem bundle_downward (S : Finset d.tree.Child) (e : E)
    (hu : d.upper e ∈ subtreeBundle d S) : d.lower e ∈ subtreeBundle d S := by
  obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (d.edge_ancestor e).trans (Finset.mem_filter.mp hua).2⟩⟩

theorem mem_bundle_cut (S : Finset d.tree.Child) (e : E) :
    e ∈ G.cut (subtreeBundle d S) ↔
      d.lower e ∈ subtreeBundle d S ∧ d.upper e ∉ subtreeBundle d S := by
  have hd := bundle_downward d S e
  rcases d.oriented e with h | h <;>
    simp only [cut, Finset.mem_filter, Finset.mem_univ, true_and, h.1, h.2] <;> tauto

theorem bundle_cut (v : V) (S : Finset d.tree.Child) (hS : S ⊆ childSet d v) :
    G.cut (subtreeBundle d S) = S.biUnion (fun w => G.cut (subtreeVertices d w)) := by
  ext e
  rw [mem_bundle_cut]
  constructor
  · rintro ⟨hl, hu⟩
    obtain ⟨w, hw, hlw⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨w, hw, (mem_subtree_cut_iff d w e).mpr
      ⟨hlw, fun h => hu (Finset.mem_biUnion.mpr ⟨w, hw, h⟩)⟩⟩
  · intro he
    obtain ⟨w, hw, hew⟩ := Finset.mem_biUnion.mp he
    have hc := (mem_subtree_cut_iff d w e).mp hew
    refine ⟨Finset.mem_biUnion.mpr ⟨w, hw, hc.1⟩, ?_⟩
    intro hu
    obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu
    have hla : d.lower e ∈ subtreeVertices d a := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (d.edge_ancestor e).trans (Finset.mem_filter.mp hua).2⟩
    by_cases haw : a = w
    · exact hc.2 (haw ▸ hua)
    · exact Finset.disjoint_left.mp (child_subtrees_disjoint d v (hS ha) (hS hw) haw) hla hc.1

theorem parent_not_bundle (v : V) (S : Finset d.tree.Child) (hS : S ⊆ childSet d v) :
    v ∉ subtreeBundle d S := by
  intro hv
  obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp hv
  have hp := (Finset.mem_filter.mp (hS hw)).2
  exact parent_not_in_subtree d w (hp.symm ▸ hvw)

theorem root_not_bundle (S : Finset d.tree.Child) : d.tree.root ∉ subtreeBundle d S := by
  intro hr
  obtain ⟨w, _, hrw⟩ := Finset.mem_biUnion.mp hr
  exact root_not_in_subtree d w hrw

theorem bundle_cut_parent_inter (v : V) (S : Finset d.tree.Child) (hS : S ⊆ childSet d v) :
    G.cut (subtreeBundle d S) ∩ G.cut {v} = S.biUnion d.group := by
  rw [bundle_cut d v S hS]
  ext e
  simp only [Finset.mem_inter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨w, hw, he⟩, hev⟩
    have hp := (Finset.mem_filter.mp (hS hw)).2
    refine ⟨w, hw, ?_⟩
    rw [← subtree_cut_parent_inter, hp]
    exact Finset.mem_inter.mpr ⟨he, hev⟩
  · rintro ⟨w, hw, he⟩
    have hp := (Finset.mem_filter.mp (hS hw)).2
    rw [← subtree_cut_parent_inter, hp] at he
    exact ⟨⟨w, hw, (Finset.mem_inter.mp he).1⟩, (Finset.mem_inter.mp he).2⟩

theorem bundle_cut_mass (x : E → ℝ) (v : V) (S : Finset d.tree.Child)
    (hS : S ⊆ childSet d v) :
    edgeSum x (G.cut (subtreeBundle d S)) =
      ∑ w ∈ S, (edgeSum x (d.group w) + edgeSum x (deletedSubtreeCut d w)) := by
  rw [bundle_cut d v S hS]
  change (∑ e ∈ S.biUnion _, x e) = _
  rw [Finset.sum_biUnion (fun a ha b hb hab => child_cuts_disjoint d v (hS ha) (hS hb) hab)]
  apply Finset.sum_congr rfl
  intro w _
  rw [subtree_cut_partition]
  exact Finset.sum_union (group_deletedCut_disjoint d w)

theorem vertex_bundle_cut_mass (hsimple : G.IsSimple) (x : E → ℝ) (v : V)
    (S : Finset d.tree.Child) (hS : S ⊆ childSet d v) :
    edgeSum x (G.cut (insert v (subtreeBundle d S))) = G.degree x v -
      (∑ w ∈ S, edgeSum x (d.group w)) + ∑ w ∈ S, edgeSum x (deletedSubtreeCut d w) := by
  have h := cut_insert_weight_identity G x (subtreeBundle d S) v (parent_not_bundle d v S hS)
  rw [bundle_cut_parent_inter d v S hS, bundle_cut_mass d x v S hS,
    ← loopless_degree_eq_cut G hsimple.1] at h
  have hg : edgeSum x (S.biUnion d.group) = ∑ w ∈ S, edgeSum x (d.group w) :=
    Finset.sum_biUnion (fun a _ b _ hab => d.groups_disjoint a b hab)
  rw [hg, Finset.sum_add_distrib] at h
  linarith

end TSP.Chapter11
