import Equivariant.TriangleCoordinates
import Equivariant.FilteredCanonical

namespace Equivariant

def sidePoint : TriangleSide → ℝ → Point
  | .bottom => fun t => (t,0)
  | .left => fun t => (0,t)
  | .diagonal => fun t => (1-t,t)

lemma boundaryTrace_sidePoint (side : TriangleSide) (u : Point → ℝ) (t : ℝ) :
    boundaryTrace side u t=u (sidePoint side t) := by cases side <;> rfl

lemma sidePoint_mem (side : TriangleSide) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    sidePoint side t ∈ standardTriangle := by
  cases side <;> dsimp [sidePoint,standardTriangle] <;> constructor
  all_goals first | linarith [ht.1,ht.2] | constructor <;> linarith [ht.1,ht.2]

lemma unit_grid_triangle_vertices {x : Point} (hx : OnGrid 1 x) (hT : x ∈ standardTriangle) :
    x=(0,0) ∨ x=(1,0) ∨ x=(0,1) := by
  obtain ⟨i,j,rfl⟩ := hx
  simp only [Nat.cast_one,div_one] at *
  change 0 ≤ (i:ℝ) ∧ 0 ≤ (j:ℝ) ∧ (i:ℝ)+j ≤ 1 at hT
  have hi : (0:ℤ) ≤ i := by exact_mod_cast hT.1
  have hj : (0:ℤ) ≤ j := by exact_mod_cast hT.2.1
  have hij : i+j ≤ 1 := by exact_mod_cast hT.2.2
  have h : (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=0 ∧ j=1) := by omega
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

lemma triangleCoordinates_grid (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    {x : Point} (hx : OnGrid q x) : OnGrid 1 (triangleCoordinates q i j b x) := by
  obtain ⟨a,d,rfl⟩ := hx
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases b
  · refine ⟨i-a,j-d,?_⟩
    ext <;> simp [triangleCoordinates,orientationSign] <;> field_simp <;> ring
  · refine ⟨a-i,d-j,?_⟩
    ext <;> simp [triangleCoordinates,orientationSign] <;> field_simp

lemma trianglePoint_unit_grid (q : ℕ) (i j : ℤ) (b : Bool)
    {x : Point} (hx : OnGrid 1 x) : OnGrid q (trianglePoint q i j b x) := by
  obtain ⟨a,d,rfl⟩ := hx
  cases b
  · exact ⟨i-a,j-d,by ext <;> simp [trianglePoint,orientationSign,sub_eq_add_neg]⟩
  · exact ⟨i+a,j+d,by ext <;> simp [trianglePoint,orientationSign]⟩

lemma trianglePoint_zero_vertices (q : ℕ) (i j : ℤ) (b : Bool) (u : Point → ℝ)
    (hz : ∀ x, OnGrid q x → u x=0) : ZeroTriangleVertices (u ∘ trianglePoint q i j b) := by
  have h0 : OnGrid 1 ((0,0):Point) := ⟨0,0,by simp⟩
  have h1 : OnGrid 1 ((1,0):Point) := ⟨1,0,by simp⟩
  have h2 : OnGrid 1 ((0,1):Point) := ⟨0,1,by simp⟩
  exact ⟨hz _ (trianglePoint_unit_grid q i j b h0),
    hz _ (trianglePoint_unit_grid q i j b h1),hz _ (trianglePoint_unit_grid q i j b h2)⟩

lemma triangleCoordinates_zero_grid (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (v : Point → ℝ) (hz : ZeroTriangleVertices v) :
    ∀ x ∈ triangle q i j b, OnGrid q x → v (triangleCoordinates q i j b x)=0 := by
  intro x hT hx
  rcases unit_grid_triangle_vertices (triangleCoordinates_grid q hq i j b hx)
    (triangleCoordinates_mem q hq i j b hT) with h | h | h
  · rw [h]; exact hz.1
  · rw [h]; exact hz.2.1
  · rw [h]; exact hz.2.2

/-- The sample retained by the filter is an actual refined grid point on
any of the three sides of any coarse triangle. -/
lemma trianglePoint_refined_side (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (i j : ℤ) (b : Bool) (side : TriangleSide) :
    OnGrid (m*q) (trianglePoint q i j b (sidePoint side (1/(m:ℝ)))) := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases b <;> cases side
  · refine ⟨(m:ℤ)*i-1,(m:ℤ)*j,?_⟩
    ext <;> simp [trianglePoint,sidePoint,orientationSign] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i,(m:ℤ)*j-1,?_⟩
    ext <;> simp [trianglePoint,sidePoint,orientationSign] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i-m+1,(m:ℤ)*j-1,?_⟩
    ext <;> simp [trianglePoint,sidePoint,orientationSign] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i+1,(m:ℤ)*j,?_⟩
    ext <;> simp [trianglePoint,sidePoint,orientationSign] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i,(m:ℤ)*j+1,?_⟩
    ext <;> simp [trianglePoint,sidePoint,orientationSign] <;> field_simp <;> ring
  · refine ⟨(m:ℤ)*i+m-1,(m:ℤ)*j+1,?_⟩
    ext <;> simp [trianglePoint,sidePoint,orientationSign] <;> field_simp <;> ring

end Equivariant
