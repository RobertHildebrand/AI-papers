import Equivariant.FilteredData
import Equivariant.GridArithmetic
import Equivariant.EdgeIntersections

namespace Equivariant

lemma signed_edge_explicit (q : ℕ) (g : SignedMove) (hg : OnGrid q g.shift)
    (i j : ℤ) (d : EdgeDirection) :
    ∃ k l : ℤ, ∃ r : Bool, ∀ t, g.apply (edgePoint q i j d t)=edgePoint q k l d (edgeParameter r t) := by
  obtain ⟨a,b,hab⟩ := hg
  rcases g.sign_cases with hsign | hsign
  · refine ⟨i+a,j+b,false,?_⟩
    intro t
    ext <;> simp [SignedMove.apply,edgePoint,edgeParameter,hsign,hab] <;> ring
  · cases d
    · refine ⟨a-i-1,b-j,true,?_⟩
      intro t
      ext <;> simp [SignedMove.apply,edgePoint,edgeParameter,edgeVector,hsign,hab] <;> ring
    · refine ⟨a-i,b-j-1,true,?_⟩
      intro t
      ext <;> simp [SignedMove.apply,edgePoint,edgeParameter,edgeVector,hsign,hab] <;> ring
    · refine ⟨a-i-1,b-j+1,true,?_⟩
      intro t
      ext <;> simp [SignedMove.apply,edgePoint,edgeParameter,edgeVector,hsign,hab] <;> ring

/-- Any signed grid identification of edges has parameter t or 1-t.
The midpoint and uniqueness of an edge interior identify the target edge. -/
theorem signed_edge_chart (q : ℕ) (hq : 0 < q) (g : SignedMove) (hg : OnGrid q g.shift)
    (i j k l : ℤ) (d e : EdgeDirection)
    (hmap : Set.MapsTo g.apply ((GridFace.edge i j d).carrier q) ((GridFace.edge k l e).carrier q)) :
    ∃ r : Bool, ∀ t, g.apply (edgePoint q i j d t)=edgePoint q k l e (edgeParameter r t) := by
  obtain ⟨a,b,r,hr⟩ := signed_edge_explicit q g hg i j d
  have hmid := hmap (edgePoint_mem q i j d (1/2) (by norm_num))
  obtain ⟨t,ht,he⟩ := hmid
  change edgePoint q k l e t=g.apply (edgePoint q i j d (1/2)) at he
  rw [hr] at he
  have hstrict : edgeParameter r (1/2) ∈ Set.Ioo (0:ℝ) 1 := by cases r <;> norm_num [edgeParameter]
  obtain ⟨rfl,rfl,rfl,_⟩ := edge_interior_unique q hq a b k l d e _ t hstrict ht he.symm
  exact ⟨r,hr⟩

/-- The common filter retains every signed edge identification, including
those induced by a vertex in any slot of the original relation. -/
theorem filtered_signed_edge_transport (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (g : SignedMove) (hg : OnGrid q g.shift)
    (i j k l : ℤ) (d e : EdgeDirection)
    (hmap : Set.MapsTo g.apply ((GridFace.edge i j d).carrier q) ((GridFace.edge k l e).carrier q))
    (u v : Point → ℝ) (H : GlobalFilteredEdges m q s u v)
    (he : ∀ x ∈ (GridFace.edge i j d).carrier q, u (g.apply x)=g.sign*u x) :
    ∀ x ∈ (GridFace.edge i j d).carrier q, v (g.apply x)=g.sign*v x := by
  obtain ⟨r,hr⟩ := signed_edge_chart q hq g hg i j k l d e hmap
  have hsource : Set.EqOn ((u ∘ edgePoint q k l e) ∘ edgeParameter r)
      (g.sign • (u ∘ edgePoint q i j d)) (Set.Icc 0 1) := by
    intro t ht
    change u (edgePoint q k l e (edgeParameter r t))=g.sign*u (edgePoint q i j d t)
    rw [←hr,he _ (edgePoint_mem q i j d t ht)]
  have hf := traceFilter_congr m s hs _ _ hsource
  rw [traceFilter_orientation,map_smul] at hf
  rintro x ⟨t,ht,rfl⟩
  change v (g.apply (edgePoint q i j d t))=g.sign*v (edgePoint q i j d t)
  rw [hr,H k l e _ (edgeParameter_mem r ht),H i j d t ht]
  exact congrFun hf t

end Equivariant
