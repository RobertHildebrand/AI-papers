import Equivariant.Geometry

namespace Equivariant

/-- Every coarse triangle has the invertible affine presentation used by
the transport and component-reconstruction theorems. -/
theorem triangle_affine_presentation (q : ℕ) (hq : 0 < q)
    (i j : ℤ) (positive : Bool) :
    ∃ (L : Point ≃ₗ[ℝ] Point) (v : Point),
      triangle q i j positive=(fun y => v+L y) '' standardTriangle := by
  let s : ℝ := if positive then 1 else -1
  have hs : s ≠ 0 := by cases positive <;> norm_num [s]
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  let L : Point ≃ₗ[ℝ] Point := LinearEquiv.smulOfNeZero ℝ Point (s/q) (div_ne_zero hs hq0)
  refine ⟨L,((i:ℝ)/q,(j:ℝ)/q),?_⟩
  unfold triangle
  congr 1
  funext x
  ext
  · change ((i:ℝ)+s*x.1)/q = (i:ℝ)/q+(s/q)*x.1
    ring
  · change ((j:ℝ)+s*x.2)/q = (j:ℝ)/q+(s/q)*x.2
    ring

lemma linear_on_pair (g : Point →ₗ[ℝ] ℝ) (x : Point) :
    g x=x.1*g (1,0)+x.2*g (0,1) := by
  have hx : x=x.1 • ((1:ℝ),0)+x.2 • (0,(1:ℝ)) := by ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add,map_smul,map_smul]
  rfl

/-- Affine data on an arbitrary triangle vanish if they vanish at its
three vertices. This supplies the zero-face conclusion after an interval
lemma has established affinity. -/
theorem affine_triangle_zero (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (u : Point → ℝ) (g : Point →ₗ[ℝ] ℝ) (c : ℝ)
    (haff : ∀ x ∈ (fun y => v+L y) '' standardTriangle, u x=g x+c)
    (h0 : u v=0) (h1 : u (v+L (1,0))=0) (h2 : u (v+L (0,1))=0) :
    ∀ x ∈ (fun y => v+L y) '' standardTriangle, u x=0 := by
  have hv : v ∈ (fun y => v+L y) '' standardTriangle := by
    refine ⟨(0,0),by norm_num [standardTriangle],?_⟩
    change v+L 0=v
    simp
  have hv1 : v+L (1,0) ∈ (fun y => v+L y) '' standardTriangle :=
    ⟨(1,0),by norm_num [standardTriangle],rfl⟩
  have hv2 : v+L (0,1) ∈ (fun y => v+L y) '' standardTriangle :=
    ⟨(0,1),by norm_num [standardTriangle],rfl⟩
  have hc0 := haff v hv
  have hc1 := haff (v+L (1,0)) hv1
  have hc2 := haff (v+L (0,1)) hv2
  rw [map_add] at hc1 hc2
  have hg1 : g (L (1,0))=0 := by linarith
  have hg2 : g (L (0,1))=0 := by linarith
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [haff _ ⟨y,hy,rfl⟩,map_add]
  have hyEq : g (L y)=y.1*g (L (1,0))+y.2*g (L (0,1)) :=
    linear_on_pair (g.comp L.toLinearMap) y
  rw [hyEq,hg1,hg2]
  linarith

end Equivariant
