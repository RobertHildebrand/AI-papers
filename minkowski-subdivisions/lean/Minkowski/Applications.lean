import Minkowski.Projections
namespace Minkowski
variable {ι : Type*} {P : Set (Set (Vec ι))}

def VPair (P : Set (Set (Vec ι))) (x y : Vec ι) :=
  ∃ I ∈ P, ∃ J ∈ P, ∃ K ∈ P, Ext I J K = {(x,y)}

def VertexTest (P : Set (Set (Vec ι))) :=
  ∀ x y, VPair P x y → x ∈ vertices P ∧ y ∈ vertices P ∧ x+y ∈ vertices P

theorem projected_vertices (h : SingleProjections P) : VertexTest P := by
  rintro x y ⟨I,hi,J,hj,K,hk,e⟩
  have g := h I hi J hj K hk (by rw [e]; simp)
  simpa [e,vertices,total] using g

/-- Segments generate the usual convex hull by finite iteration. -/
inductive Hull (S : Set (Vec ι)) : Vec ι → Prop
| base {x} : x ∈ S → Hull S x
| combine {x y t} : Hull S x → Hull S y → 0 ≤ t → t ≤ 1 → Hull S (mix x y t)

inductive PairHull (P : Set (Set (Vec ι))) (F : Set (Vec ι × Vec ι)) :
    Vec ι → Vec ι → Prop
| base {x y} : (x,y) ∈ F → VPair P x y → PairHull P F x y
| combine {x y u v t} : PairHull P F x y → PairHull P F u v → 0 ≤ t → t ≤ 1 →
    PairHull P F (mix x u t) (mix y v t)

def GeneratedExt (P : Set (Set (Vec ι))) :=
  ∀ I ∈ P, ∀ J ∈ P, ∀ K ∈ P, ∀ x y, (x,y) ∈ Ext I J K → PairHull P (Ext I J K) x y

def Simplicial (P : Set (Set (Vec ι))) :=
  ∀ K ∈ P, ∀ S ⊆ K ∩ vertices P, S.Nonempty → {x | Hull S x} ∈ P

theorem mix_add (x y u v : Vec ι) (t : ℝ) :
    mix x u t + mix y v t = mix (x+y) (u+v) t := by
  funext i
  simp [mix]; ring

open scoped Pointwise
theorem triangulation [Fintype ι] [LinearOrder ι] (F : Frame P) (H : Geometry P)
    (fin : FiniteFaces P) (gen : GeneratedExt P) (tri : Simplicial P) :
    GroupProperty P ↔ VertexTest P := by
  refine ⟨fun gp => projected_vertices ((full_projection_test F H fin).mp gp),fun test => ?_⟩
  apply (projection_characterization F H).mpr
  intro I hi J hj K hk
  let S := total '' Ext I J K
  let W := S ∩ vertices P
  have sub : S ⊆ K := by rw [show S = _ from (projections I J K).2.2]; exact Set.inter_subset_left
  have conv : SegConvex S := by
    rintro _ ⟨⟨x,y⟩,⟨a,b,c⟩,rfl⟩ _ ⟨⟨u,v⟩,⟨d,e,f⟩,rfl⟩ t l r
    refine ⟨(mix x u t,mix y v t),⟨H.convex I hi _ a _ d t l r,
      H.convex J hj _ b _ e t l r,?_⟩,mix_add _ _ _ _ _⟩
    change mix x u t + mix y v t ∈ K
    rw [mix_add]
    exact H.convex K hk _ c _ f t l r
  have eq : S = {z | Hull W z} := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      have h0 := gen _ hi _ hj _ hk x y h
      clear h
      change Hull W (x+y)
      induction h0 with
      | @base x y p v => exact .base ⟨⟨(x,y),p,rfl⟩,(test _ _ v).2.2⟩
      | combine _ _ l r a b => rw [mix_add]; exact .combine a b l r
    · intro h
      change Hull W z at h
      induction h with
      | base a => exact a.1
      | combine _ _ l r a b => exact conv _ a _ b _ l r
  intro z hz
  have hw : W.Nonempty := by
    have hull := (show z ∈ S from hz)
    rw [eq] at hull
    change Hull W z at hull
    suffices ∀ u, Hull W u → W.Nonempty from this z hull
    intro u p
    induction p with
    | @base x a => exact ⟨x,a⟩
    | combine _ _ _ _ ih _ => exact ih
  have face := tri K hk W (fun _ h => ⟨sub h.1,h.2⟩) hw
  rw [← eq] at face
  exact cell face z hz

def Piecewise (P : Set (Set (Vec ι))) (π : Vec ι → ℝ) :=
  ∀ I ∈ P, ∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    π (mix x y t) = (1-t)*π x + t*π y

theorem vertex_subadditivity [Fintype ι] (H : Geometry P) (gen : GeneratedExt P)
    (cov : Covers P) (vt : VertexTest P) (π : Vec ι → ℝ) (aff : Piecewise P π) :
    (∀ x y, π (x+y) ≤ π x + π y) ↔ ∀ x ∈ vertices P, ∀ y ∈ vertices P, π (x+y) ≤ π x + π y := by
  refine ⟨fun h x _ y _ => h x y,fun h x y => ?_⟩
  obtain ⟨I,hi,xi⟩ := cov x
  obtain ⟨J,hj,yj⟩ := cov y
  obtain ⟨K,hk,zk⟩ := cov (x+y)
  have hull := gen _ hi _ hj _ hk x y ⟨xi,yj,zk⟩
  clear xi yj zk
  suffices (x,y) ∈ Ext I J K ∧ π (x+y) ≤ π x + π y from this.2
  induction hull with
  | @base u v p q => exact ⟨p,h u (vt _ _ q).1 v (vt _ _ q).2.1⟩
  | @combine x y u v t _ _ l r a b =>
    obtain ⟨⟨x1,y1,z1⟩,a⟩ := a
    obtain ⟨⟨x2,y2,z2⟩,b⟩ := b
    refine ⟨⟨H.convex _ hi _ x1 _ x2 _ l r,H.convex _ hj _ y1 _ y2 _ l r,?_⟩,?_⟩
    · change mix x u t + mix y v t ∈ K
      rw [mix_add]
      exact H.convex _ hk _ z1 _ z2 _ l r
    · rw [mix_add,aff I hi x x1 u x2 _ l r,aff J hj y y1 v y2 _ l r,
        aff K hk (x+y) z1 (u+v) z2 _ l r]
      linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr r),mul_le_mul_of_nonneg_left b l]

theorem finite_test [Fintype ι] (H : Geometry P) (gen : GeneratedExt P) (cov : Covers P)
    (sp : SingleProjections P) (π : Vec ι → ℝ) (aff : Piecewise P π)
    (R : Finset (Vec ι)) (rep : ∀ x ∈ vertices P, ∃ u ∈ R, ∀ z, π (x+z) = π (u+z)) :
    (∀ x y, π (x+y) ≤ π x + π y) ↔ ∀ x ∈ R, ∀ y ∈ R, π (x+y) ≤ π x + π y := by
  refine ⟨fun h x _ y _ => h x y,fun h => ?_⟩
  apply (vertex_subadditivity H gen cov (projected_vertices sp) π aff).mpr
  intro x hx y hy
  obtain ⟨u,hu,p⟩ := rep x hx
  obtain ⟨v,hv,q⟩ := rep y hy
  have a := p 0
  have b := q 0
  simp only [add_zero] at a b
  rw [p,add_comm u y,q,add_comm v u,a,b]
  exact h _ hu _ hv
end Minkowski
