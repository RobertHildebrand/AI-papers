import Equivariant.TriangleSides
import Equivariant.ZeroEdgeConstraints

namespace Equivariant

/-- Any available canonical formula detects a nonzero triangle on its
boundary. This requires no continuity or interval lemma. -/
lemma canonical_zero_of_boundary (u : Point → ℝ) (hc : HasCanonicalVertex u)
    (hz : ∀ side t, t ∈ Set.Icc (0:ℝ) 1 → boundaryTrace side u t=0) :
    ∀ x ∈ standardTriangle, u x=0 := by
  intro x hx
  have h1 : x.1 ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1,by linarith [hx.2.1,hx.2.2]⟩
  have h2 : x.2 ∈ Set.Icc (0:ℝ) 1 := ⟨hx.2.1,by linarith [hx.1,hx.2.2]⟩
  have hsum : x.1+x.2 ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.1,hx.2.1],hx.2.2⟩
  rcases hc with hc | hc | hc
  · have he := hc x.1 x.2 hx
    have ha := hz .bottom x.1 h1
    have hb := hz .left x.2 h2
    change u (x.1,0)=0 at ha
    change u (0,x.2)=0 at hb
    simpa only [ha,hb,zero_add] using he
  · have he := hc x.1 x.2 hx
    have ha := hz .bottom (x.1+x.2) hsum
    have hb := hz .diagonal x.2 h2
    change u (x.1+x.2,0)=0 at ha
    change u (1-x.2,x.2)=0 at hb
    simpa only [ha,hb,zero_add] using he
  · have he := hc x.1 x.2 hx
    have ha := hz .left (x.1+x.2) hsum
    have hb := hz .diagonal (1-x.1) ⟨by linarith [h1.2],by linarith [h1.1]⟩
    change u (0,x.1+x.2)=0 at ha
    have hb' : u (x.1,1-x.1)=0 := by simpa [boundaryTrace] using hb
    simpa only [ha,hb',zero_add] using he

/-- If every triangle is canonical, vanishing on all coarse edges forces
the entire source to vanish. Thus the free-component alternative absorbs
the old zero-edge branch of the main proof. -/
theorem canonical_zero_of_zero_edges (q : ℕ) (hq : 0 < q) (u : Point → ℝ)
    (hc : ∀ n : TriangleIndex, HasCanonicalVertex (u ∘ trianglePoint q n.1.1 n.1.2 n.2))
    (hedge : ZeroCoarseEdges q u) : ∀ x, u x=0 := by
  intro x
  obtain ⟨i,j,b,y,hy,rfl⟩ := triangle_cover q hq x
  apply canonical_zero_of_boundary (u ∘ trianglePoint q i j b) (hc ((i,j),b)) _ y hy
  intro side t ht
  obtain ⟨k,l,d,r,hr⟩ := triangle_side_is_edge q i j b side
  rw [boundaryTrace_sidePoint]
  change u (trianglePoint q i j b (sidePoint side t))=0
  rw [hr]
  exact hedge k l d _ (edgePoint_mem q k l d _ (edgeParameter_mem r ht))

end Equivariant
