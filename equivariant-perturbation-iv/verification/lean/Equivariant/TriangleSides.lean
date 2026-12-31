import Equivariant.TriangleGridVertices
import Equivariant.EdgeIntersections

namespace Equivariant

/-- Every normalized side chart is one of the original directed grid
edges, possibly with its parameter reversed. -/
theorem triangle_side_is_edge (q : ℕ) (i j : ℤ) (b : Bool) (side : TriangleSide) :
    ∃ k l : ℤ, ∃ d : EdgeDirection, ∃ r : Bool, ∀ t : ℝ,
      trianglePoint q i j b (sidePoint side t)=edgePoint q k l d (edgeParameter r t) := by
  cases b <;> cases side
  · refine ⟨i-1,j,.horizontal,true,?_⟩
    intro t
    ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
  · refine ⟨i,j-1,.vertical,true,?_⟩
    intro t
    ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
  · refine ⟨i-1,j,.diagonal,false,?_⟩
    intro t
    ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
  · refine ⟨i,j,.horizontal,false,?_⟩
    intro t
    ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
  · refine ⟨i,j,.vertical,false,?_⟩
    intro t
    ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring
  · refine ⟨i,j+1,.diagonal,true,?_⟩
    intro t
    ext <;> simp [trianglePoint,sidePoint,orientationSign,edgePoint,edgeVector,edgeParameter] <;> ring

/-- Every frontier point is reached by one of the three normalized sides. -/
theorem triangle_frontier_side (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (x : Point) (hx : x ∈ frontier (triangle q i j b)) :
    ∃ side : TriangleSide, ∃ t ∈ Set.Icc (0:ℝ) 1,
      trianglePoint q i j b (sidePoint side t)=x := by
  have hT : x ∈ triangle q i j b := by
    have h := frontier_subset_closure hx
    rwa [(triangle_closed q hq i j b).closure_eq] at h
  have hn : x ∉ interior (triangle q i j b) := hx.2
  let y := triangleCoordinates q i j b x
  have hy : y ∈ standardTriangle := triangleCoordinates_mem q hq i j b hT
  have he : trianglePoint q i j b y=x := trianglePoint_coordinates q hq i j b x
  by_cases h2 : y.2=0
  · refine ⟨.bottom,y.1,⟨hy.1,by linarith [hy.2.2]⟩,?_⟩
    have hey : sidePoint .bottom y.1=y := Prod.ext rfl h2.symm
    rwa [hey]
  by_cases h1 : y.1=0
  · refine ⟨.left,y.2,⟨hy.2.1,by linarith [hy.2.2]⟩,?_⟩
    have hey : sidePoint .left y.2=y := Prod.ext h1.symm rfl
    rwa [hey]
  have hsum : y.1+y.2=1 := by
    by_contra h
    have hy1 : 0 < y.1 := lt_of_le_of_ne hy.1 (Ne.symm h1)
    have hy2 : 0 < y.2 := lt_of_le_of_ne hy.2.1 (Ne.symm h2)
    have hy3 : y.1+y.2 < 1 := lt_of_le_of_ne hy.2.2 h
    apply hn
    cases b
    · rw [triangle_interior_negative q hq]
      dsimp [y,triangleCoordinates,orientationSign] at hy1 hy2 hy3
      exact ⟨by linarith,by linarith,by nlinarith⟩
    · rw [triangle_interior_positive q hq]
      dsimp [y,triangleCoordinates,orientationSign] at hy1 hy2 hy3
      exact ⟨by linarith,by linarith,by nlinarith⟩
  refine ⟨.diagonal,y.2,⟨hy.2.1,by linarith [hy.1]⟩,?_⟩
  have hey : sidePoint .diagonal y.2=y := Prod.ext (by dsimp [sidePoint]; linarith) rfl
  rwa [hey]

end Equivariant
