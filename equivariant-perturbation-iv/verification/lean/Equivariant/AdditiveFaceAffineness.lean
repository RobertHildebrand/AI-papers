import Equivariant.RelativeInteriorZero
import Equivariant.GridSkeleton
import Equivariant.AdditiveDomains
import Equivariant.FiniteGroupCriterion

namespace Equivariant

lemma face_contained_triangle (q : ℕ) (hq : 0 < q) (I : GridFace) :
    ∃ n : TriangleIndex, I.carrier q ⊆ indexedTriangle q n := by
  cases I with
  | vertex i j =>
    refine ⟨((i,j),true),?_⟩
    intro x hx
    have he := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨(0,0),by norm_num [standardTriangle],by simp⟩
  | edge i j d =>
    obtain ⟨n,hn⟩ := edge_on_triangle_frontier q hq i j d
    refine ⟨n,?_⟩
    intro x hx
    have h := frontier_subset_closure (hn hx)
    change x ∈ closure (triangle q n.1.1 n.1.2 n.2) at h
    rwa [(triangle_closed q hq n.1.1 n.1.2 n.2).closure_eq] at h
  | triangle i j b => exact ⟨((i,j),b),fun _ hx => hx⟩

noncomputable def scalarPlaneAffine (a b c : ℝ) : Point →ᵃ[ℝ] ℝ where
  toFun x := a*x.1+b*x.2+c
  linear := a • LinearMap.fst ℝ ℝ ℝ+b • LinearMap.snd ℝ ℝ ℝ
  map_vadd' := by intro x y; simp; ring

lemma GridFace.affine_profile (q : ℕ) (hq : 0 < q) (I : GridFace)
    (π : Point → ℝ) (hπ : PiecewiseAffine q π) :
    ∃ A : Point →ᵃ[ℝ] ℝ, Set.EqOn π A (I.carrier q) := by
  obtain ⟨n,hn⟩ := face_contained_triangle q hq I
  obtain ⟨a,b,c,h⟩ := hπ.2 n.1.1 n.1.2 n.2
  exact ⟨scalarPlaneAffine a b c,fun x hx => h x (hn hx)⟩

/-- On every feasible face triple, subadditivity slack is affine. -/
theorem additive_slack_affine_on_faces (q : ℕ) (hq : 0 < q) (I J K : GridFace)
    (π : Point → ℝ) (hπ : PiecewiseAffine q π) :
    ∃ A : (Point × Point) →ᵃ[ℝ] ℝ, ∀ z ∈ additiveDomain (I.carrier q) (J.carrier q) (K.carrier q),
      A z=π z.1+π z.2-π (z.1+z.2) := by
  obtain ⟨F,hF⟩ := I.affine_profile q hq π hπ
  obtain ⟨G,hG⟩ := J.affine_profile q hq π hπ
  obtain ⟨H,hH⟩ := K.affine_profile q hq π hπ
  let p₁ : (Point × Point) →ₗ[ℝ] Point := LinearMap.fst ℝ Point Point
  let p₂ : (Point × Point) →ₗ[ℝ] Point := LinearMap.snd ℝ Point Point
  let A := F.comp p₁.toAffineMap+G.comp p₂.toAffineMap-H.comp (p₁+p₂).toAffineMap
  refine ⟨A,?_⟩
  intro z hz
  change F z.1+G z.2-H (z.1+z.2)=_
  rw [←hF hz.1,←hG hz.2.1,←hH hz.2.2]

/-- An additive pair in the relative interior of its feasible face triple
forces the entire triple to be additive. This is the local analytic step
in the geometric additive-face cover, independent of projection geometry. -/
theorem additive_face_of_relativeInterior (q : ℕ) (hq : 0 < q) (I J K : GridFace)
    (π : Point → ℝ) (hπ : PiecewiseAffine q π) (hsub : SubadditiveProfile π)
    (p : Point × Point) (hp : p ∈ intrinsicInterior ℝ (additiveDomain (I.carrier q) (J.carrier q) (K.carrier q)))
    (hzero : π p.1+π p.2=π (p.1+p.2)) :
    ∀ x ∈ I.carrier q, ∀ y ∈ J.carrier q, x+y ∈ K.carrier q → π x+π y=π (x+y) := by
  obtain ⟨A,hA⟩ := additive_slack_affine_on_faces q hq I J K π hπ
  have hnonneg : ∀ z ∈ additiveDomain (I.carrier q) (J.carrier q) (K.carrier q), 0 ≤ A z := by
    intro z hz
    rw [hA z hz]
    exact sub_nonneg.mpr (hsub z.1 z.2)
  have hz : A p=0 := by rw [hA p (intrinsicInterior_subset hp),hzero,sub_self]
  have he := affine_zero_of_intrinsicInterior _ A p hp hnonneg hz
  intro x hx y hy hxy
  have h := he (x,y) ⟨hx,hy,hxy⟩
  rw [hA (x,y) ⟨hx,hy,hxy⟩] at h
  exact sub_eq_zero.mp h

end Equivariant
