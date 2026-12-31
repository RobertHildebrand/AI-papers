import Equivariant.FaceEquations
import Equivariant.AffineTriangles

namespace Equivariant

def edgeNormal : EdgeDirection → Point →ₗ[ℝ] ℝ
  | .horizontal => LinearMap.snd ℝ ℝ ℝ
  | .vertical => LinearMap.fst ℝ ℝ ℝ
  | .diagonal => LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

lemma normal_on_edge (a b : EdgeDirection) : edgeNormal a (edgeVector b)=0 ↔ a=b := by
  cases a <;> cases b <;> norm_num [edgeNormal,edgeVector] <;> decide

lemma edgeNormal_ne_zero (a : EdgeDirection) : edgeNormal a ≠ 0 := by
  cases a
  · intro h
    have he := LinearMap.congr_fun h ((0:ℝ),1)
    norm_num [edgeNormal] at he
  · intro h
    have he := LinearMap.congr_fun h ((1:ℝ),0)
    norm_num [edgeNormal] at he
  · intro h
    have he := LinearMap.congr_fun h ((1:ℝ),0)
    norm_num [edgeNormal] at he

def ConstantOn (f : Point → ℝ) (S : Set Point) : Prop :=
  ∃ c : ℝ, ∀ x ∈ S, f x=c

lemma linear_constant_triangle_zero (g : Point →ₗ[ℝ] ℝ)
    (L : Point ≃ₗ[ℝ] Point) (v : Point)
    (h : ConstantOn g ((fun y => v+L y) '' standardTriangle)) : g=0 := by
  obtain ⟨c,hc⟩ := h
  have h0 : g v=c := by
    apply hc
    refine ⟨(0,0),by norm_num [standardTriangle],?_⟩
    change v+L 0=v
    simp
  have h1 : g (v+L (1,0))=c := hc _ ⟨(1,0),by norm_num [standardTriangle],rfl⟩
  have h2 : g (v+L (0,1))=c := hc _ ⟨(0,1),by norm_num [standardTriangle],rfl⟩
  rw [map_add] at h1 h2
  have hg1 : g (L (1,0))=0 := by linarith
  have hg2 : g (L (0,1))=0 := by linarith
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := L.surjective x
  have he := linear_on_pair (g.comp L.toLinearMap) y
  change g (L y)=y.1*g (L (1,0))+y.2*g (L (0,1)) at he
  simp only [hg1,hg2,mul_zero,add_zero] at he
  exact he

lemma normal_not_constant_triangle (q : ℕ) (hq : 0 < q)
    (i j : ℤ) (b : Bool) (d : EdgeDirection) :
    ¬ ConstantOn (edgeNormal d) (triangle q i j b) := by
  obtain ⟨L,v,hshape⟩ := triangle_affine_presentation q hq i j b
  rw [hshape]
  intro h
  exact edgeNormal_ne_zero d (linear_constant_triangle_zero _ L v h)

/-- A linear functional is constant on a nondegenerate grid edge precisely
when it annihilates the edge direction. -/
lemma normal_constant_edge_iff (q : ℕ) (hq : 0 < q) (i j : ℤ) (a b : EdgeDirection) :
    ConstantOn (edgeNormal a) ((GridFace.edge i j b).carrier q) ↔ a=b := by
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  let p : Point := ((i:ℝ)/q,(j:ℝ)/q)
  constructor
  · rintro ⟨c,hc⟩
    have h0 : edgeNormal a p=c := by
      apply hc
      refine ⟨0,by norm_num,?_⟩
      simp [p]
    have h1 : edgeNormal a (p+(1/(q:ℝ)) • edgeVector b)=c :=
      hc _ ⟨1,by norm_num,rfl⟩
    rw [map_add,map_smul] at h1
    have hprod : (1/(q:ℝ))*edgeNormal a (edgeVector b)=0 := by
      change edgeNormal a p+(1/(q:ℝ))*edgeNormal a (edgeVector b)=c at h1
      linarith
    apply (normal_on_edge a b).mp
    exact (mul_eq_zero.mp hprod).resolve_left (by positivity)
  · intro h
    subst b
    refine ⟨edgeNormal a p,?_⟩
    rintro x ⟨t,ht,rfl⟩
    change edgeNormal a (p+(t/(q:ℝ)) • edgeVector a)=edgeNormal a p
    rw [map_add,map_smul,(normal_on_edge a a).mpr rfl]
    simp

lemma normal_constant_vertex (q : ℕ) (i j : ℤ) (d : EdgeDirection) :
    ConstantOn (edgeNormal d) ((GridFace.vertex i j).carrier q) := by
  refine ⟨edgeNormal d ((i:ℝ)/q,(j:ℝ)/q),?_⟩
  intro x hx
  exact congrArg (edgeNormal d) (Set.mem_singleton_iff.mp hx)

/-- Parallel first and second faces force constancy of the same normal
on the sum face by validity. -/
theorem constant_normal_sum (g : Point →ₗ[ℝ] ℝ) (I J K : Set Point)
    (hI : ConstantOn g I) (hJ : ConstantOn g J)
    (hvalid : ∀ z ∈ K, ∃ x ∈ I, ∃ y ∈ J, x+y=z) : ConstantOn g K := by
  obtain ⟨a,ha⟩ := hI
  obtain ⟨b,hb⟩ := hJ
  refine ⟨a+b,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := hvalid z hz
  rw [map_add,ha x hx,hb y hy]

end Equivariant
