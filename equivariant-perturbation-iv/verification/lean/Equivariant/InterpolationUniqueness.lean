import Equivariant.GridTriangleRigidity
import Equivariant.TriangulationGeometry
import Equivariant.MeshRefinement

namespace Equivariant

lemma PiecewiseAffine.add {q : ℕ} {u v : Point → ℝ}
    (hu : PiecewiseAffine q u) (hv : PiecewiseAffine q v) : PiecewiseAffine q (fun x => u x+v x) := by
  refine ⟨hu.1.add hv.1,?_⟩
  intro i j b
  obtain ⟨a,c,d,he⟩ := hu.2 i j b
  obtain ⟨a',c',d',he'⟩ := hv.2 i j b
  refine ⟨a+a',c+c',d+d',?_⟩
  intro x hx
  dsimp only
  rw [he x hx,he' x hx]
  ring

lemma PiecewiseAffine.sub {q : ℕ} {u v : Point → ℝ}
    (hu : PiecewiseAffine q u) (hv : PiecewiseAffine q v) : PiecewiseAffine q (fun x => u x-v x) := by
  refine ⟨hu.1.sub hv.1,?_⟩
  intro i j b
  obtain ⟨a,c,d,he⟩ := hu.2 i j b
  obtain ⟨a',c',d',he'⟩ := hv.2 i j b
  refine ⟨a-a',c-c',d-d',?_⟩
  intro x hx
  dsimp only
  rw [he x hx,he' x hx]
  ring

/-- Coarse vertex values uniquely determine a continuous piecewise-affine
function on the standard triangulation. -/
theorem piecewiseAffine_eq_of_grid_eq (q : ℕ) (hq : 0 < q) (u v : Point → ℝ)
    (hu : PiecewiseAffine q u) (hv : PiecewiseAffine q v)
    (hgrid : ∀ x, OnGrid q x → u x=v x) : u=v := by
  have hd := hu.sub hv
  funext x
  obtain ⟨i,j,b,hx⟩ := triangle_cover q hq x
  obtain ⟨a,c,d,he⟩ := hd.2 i j b
  let L : Point →ₗ[ℝ] ℝ := a • LinearMap.fst ℝ ℝ ℝ+c • LinearMap.snd ℝ ℝ ℝ
  have haff : ∀ y ∈ triangle q i j b, (u y-v y)=L y+d := by
    intro y hy
    simpa only [L,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.fst_apply,LinearMap.snd_apply,smul_eq_mul] using he y hy
  have hz := affine_grid_triangle_zero q hq i j b (fun y => u y-v y) L d haff
    (fun y hy => sub_eq_zero.mpr (hgrid y hy)) x hx
  exact sub_eq_zero.mp hz

/-- Refining the triangulation preserves piecewise affinity. -/
theorem PiecewiseAffine.refine {q m : ℕ} (hq : 0 < q) (hm : 0 < m)
    {u : Point → ℝ} (hu : PiecewiseAffine q u) : PiecewiseAffine (m*q) u := by
  refine ⟨hu.1,?_⟩
  intro i j b
  obtain ⟨a,c,o,hsub⟩ := mesh_refines q m hq hm i j b
  obtain ⟨A,B,C,hABC⟩ := hu.2 a c o
  exact ⟨A,B,C,fun x hx => hABC x (hsub hx)⟩

end Equivariant
