import Equivariant.CanonicalVertices
import Equivariant.RefinedReconstruction
import Equivariant.TriangulationGeometry

namespace Equivariant

lemma swapPoint_triangle (r : ℕ) (hr : 0 < r) (i j : ℤ) (b : Bool)
    (x : Point) (hx : x ∈ triangle r i j b) : swapPoint x ∈ triangle r j i b := by
  cases b
  · rw [triangle_negative_iff r hr] at hx ⊢
    exact ⟨hx.2.1,hx.1,by dsimp [swapPoint]; nlinarith [hx.2.2]⟩
  · rw [triangle_positive_iff r hr] at hx ⊢
    exact ⟨hx.2.1,hx.1,by dsimp [swapPoint]; nlinarith [hx.2.2]⟩

def mirrorIndex (r : ℕ) (i j : ℤ) (b : Bool) : ℤ :=
  (r:ℤ)-i-j-(if b then 1 else -1)

lemma mirrorIndex_involution (r : ℕ) (i j : ℤ) (b : Bool) :
    mirrorIndex r (mirrorIndex r i j b) j b=i := by unfold mirrorIndex; ring

lemma mirrorPoint_involution (x : Point) : mirrorPoint (mirrorPoint x)=x := by
  ext <;> simp [mirrorPoint] <;> ring

lemma mirrorPoint_triangle (r : ℕ) (hr : 0 < r) (i j : ℤ) (b : Bool)
    (x : Point) (hx : x ∈ triangle r i j b) :
    mirrorPoint x ∈ triangle r (mirrorIndex r i j b) j b := by
  cases b
  · rw [triangle_negative_iff r hr] at hx ⊢
    dsimp [mirrorPoint,mirrorIndex]
    push_cast
    exact ⟨by nlinarith [hx.2.2],hx.2.1,by nlinarith [hx.1]⟩
  · rw [triangle_positive_iff r hr] at hx ⊢
    dsimp [mirrorPoint,mirrorIndex]
    push_cast
    exact ⟨by nlinarith [hx.2.2],hx.2.1,by nlinarith [hx.1]⟩

lemma piecewiseAffineOn_swap (r : ℕ) (hr : 0 < r) (u : Point → ℝ)
    (hu : PiecewiseAffineOn r standardTriangle u) :
    PiecewiseAffineOn r standardTriangle (u ∘ swapPoint) := by
  refine ⟨hu.1.comp (by unfold swapPoint; fun_prop) (fun _ hx => swapPoint_mem hx),?_⟩
  intro i j b hsub
  have hsub' : triangle r j i b ⊆ standardTriangle := by
    intro x hx
    have h := hsub (swapPoint_triangle r hr j i b x hx)
    have h' := swapPoint_mem h
    exact h'
  obtain ⟨a,c,d,he⟩ := hu.2 j i b hsub'
  refine ⟨c,a,d,?_⟩
  intro x hx
  change u (swapPoint x)=_
  rw [he _ (swapPoint_triangle r hr i j b x hx)]
  dsimp [swapPoint]
  ring

lemma piecewiseAffineOn_mirror (r : ℕ) (hr : 0 < r) (u : Point → ℝ)
    (hu : PiecewiseAffineOn r standardTriangle u) :
    PiecewiseAffineOn r standardTriangle (u ∘ mirrorPoint) := by
  refine ⟨hu.1.comp (by unfold mirrorPoint; fun_prop) (fun _ hx => mirrorPoint_mem hx),?_⟩
  intro i j b hsub
  have hsub' : triangle r (mirrorIndex r i j b) j b ⊆ standardTriangle := by
    intro x hx
    have he := mirrorPoint_triangle r hr (mirrorIndex r i j b) j b x hx
    rw [mirrorIndex_involution] at he
    have h := mirrorPoint_mem (hsub he)
    rwa [mirrorPoint_involution] at h
  obtain ⟨a,c,d,he⟩ := hu.2 (mirrorIndex r i j b) j b hsub'
  refine ⟨-a,c-a,a+d,?_⟩
  intro x hx
  change u (mirrorPoint x)=_
  rw [he _ (mirrorPoint_triangle r hr i j b x hx)]
  dsimp [mirrorPoint]
  ring

/-- Reconstruction at the other vertices preserves the actual triangular
mesh as well; no axis-aligned rectangle approximation is used. -/
theorem all_vertex_reconstruction_piecewise (m : ℕ) (hm : 0 < m)
    (a b : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1))
    (hga : GridAffine m a) (hgb : GridAffine m b) :
    PiecewiseAffineOn m standardTriangle (fromBoundary a b) ∧
    PiecewiseAffineOn m standardTriangle (fromBoundary a b ∘ mirrorPoint) ∧
    PiecewiseAffineOn m standardTriangle ((fromBoundary a b ∘ mirrorPoint) ∘ swapPoint) := by
  have h := fromBoundary_piecewiseAffineOn m hm a b ha hb hga hgb
  exact ⟨h,piecewiseAffineOn_mirror m hm _ h,
    piecewiseAffineOn_swap m hm _ (piecewiseAffineOn_mirror m hm _ h)⟩

end Equivariant
