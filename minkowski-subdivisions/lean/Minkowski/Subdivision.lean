import Minkowski.Dimension
import Minkowski.Applications
namespace Minkowski
variable {ι : Type*} {P : Set (Set (Vec ι))}

/-- A bounded, face-to-face presentation in arbitrary coordinates. -/
structure ComplexData (P : Set (Set (Vec ι))) : Prop where
  cover : Covers P
  meet : ∀ C ∈ P, ∀ D ∈ P, (C ∩ D).Nonempty → C ∩ D ∈ P
  face : ∀ C ∈ P, ∀ D ∈ P, ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ,
    0 < t → t < 1 → mix x y t ∈ D → y ∈ D
  bounded : ∀ C ∈ P, ∃ B : Vec ι, ∀ x ∈ C, ∀ i, |x i| ≤ B i
  finite : ∀ B : Vec ι, {C ∈ P | ∃ x ∈ C, ∀ i, |x i| ≤ B i}.Finite
  inhabited : ∀ C ∈ P, C.Nonempty
  convex : ∀ C ∈ P, SegConvex C
  hull : ∀ C ∈ P, ∀ x ∈ C, Hull (C ∩ vertices P) x

theorem positive_hull {S : Set (Vec ι)} {x : Vec ι} (h : Hull S x) :
    ∃ (r : ℕ) (w : Fin r → Vec ι) (c : Fin r → ℝ),
      (∀ j, w j ∈ S) ∧ (∀ j, 0 ≤ c j) ∧ ∀ i, x i = ∑ j, c j * w j i := by
  induction h with
  | @base x hx => exact ⟨1,fun _ => x,fun _ => 1,fun _ => hx,fun _ => le_rfl.trans zero_le_one,by simp⟩
  | @combine x y t _ _ l r a b =>
    obtain ⟨n,u,c,hu,hc,hx⟩ := a
    obtain ⟨m,v,d,hv,hd,hy⟩ := b
    refine ⟨n+m,Fin.addCases (motive:=fun _ => Vec ι) u v,
      Fin.addCases (motive:=fun _ => ℝ) (fun j => (1-t)*c j) (fun j => t*d j),?_,?_,?_⟩
    · intro j
      cases j using Fin.addCases <;> simp [hu,hv]
    · intro j
      cases j using Fin.addCases
      · simpa using mul_nonneg (sub_nonneg.mpr r) (hc ‹_›)
      · simpa using mul_nonneg l (hd ‹_›)
    · intro i
      simp only [mix,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,hx i,hy i,
        Fin.sum_univ_add,Fin.addCases_left,Fin.addCases_right,mul_assoc,← Finset.mul_sum]
      ring

namespace ComplexData
variable (D : ComplexData P)
include D
theorem finiteFaces : FiniteFaces P := by
  intro C hC
  obtain ⟨B,b⟩ := D.bounded C hC
  apply (D.finite B).subset
  rintro A ⟨h,s⟩
  obtain ⟨x,hx⟩ := D.inhabited A h
  exact ⟨h,x,hx,b x (s hx)⟩

theorem finiteVertices : LocallyFinitePoints (vertices P) := by
  intro B
  apply Set.Finite.of_finite_image (f:=fun x => ({x} : Set (Vec ι)))
  · apply (D.finite B).subset
    rintro _ ⟨x,⟨hx,b⟩,rfl⟩
    exact ⟨hx,x,rfl,b⟩
  · intro x _ y _ e
    simpa using e

theorem generates : Generates (vertices P) := by
  intro x
  obtain ⟨C,h,hx⟩ := D.cover x
  obtain ⟨r,w,c,a,b,e⟩ := positive_hull (D.hull C h x hx)
  exact ⟨r,w,c,fun j => (a j).2,b,e⟩

theorem carrier (x : Vec ι) : carried P x ∈ P := by
  let S := {C ∈ P | x ∈ C}
  have f : S.Finite := (D.finite (fun i => |x i|)).subset
    (fun _ h => ⟨h.1,x,h.2,fun _ => le_rfl⟩)
  obtain ⟨C,hC,hx⟩ := D.cover x
  obtain ⟨A,⟨ha,p⟩,m⟩ := f.exists_minimal ⟨C,hC,hx⟩
  suffices carried P x = A by rwa [this]
  exact Set.Subset.antisymm (fun _ h => h _ ha p) (fun _ hy B hb q =>
    (m (show A ∩ B ∈ S from ⟨D.meet _ ha _ hb ⟨x,p,q⟩,p,q⟩) Set.inter_subset_left hy).2)

theorem realized (C : Set (Vec ι)) (hC : C ∈ P) : ∃ x, carried P x = C := by
  let S := (carried P) '' C
  have f : S.Finite := (D.finiteFaces _ hC).subset (by
    rintro _ ⟨x,h,rfl⟩
    exact ⟨D.carrier x,fun _ hy => hy C hC h⟩)
  obtain ⟨_,⟨x,hx,rfl⟩,m⟩ := f.exists_maximal ((D.inhabited _ hC).image _)
  refine ⟨x,Set.Subset.antisymm (fun _ h => h _ hC hx) ?_⟩
  intro y hy
  let z := mix x y (1/2)
  have hz : z ∈ C := D.convex _ hC x hx y hy _ (by norm_num) (by norm_num)
  have he : mix y x (1/2) = z := by funext i; simp [z,mix]; ring
  have sub : carried P x ⊆ carried P z := fun _ h A ha p =>
    h A ha (D.face _ hC _ ha y hy x hx _ (by norm_num) (by norm_num) (he.symm ▸ p))
  exact m (show carried P z ∈ S from ⟨z,hz,rfl⟩) sub
    (show y ∈ carried P z from fun A ha p => D.face _ hC _ ha x hx y hy _ (by norm_num) (by norm_num) p)
end ComplexData
end Minkowski

namespace Minkowski
variable {ι : Type*} {P : Set (Set (Vec ι))}
def UnitEdges [DecidableEq ι] (P : Set (Set (Vec ι))) :=
  ∀ i, EdgeVector P (spike i 1)

namespace ComplexData
variable (D : ComplexData P)
include D

theorem meets : Meets P := by
  intro A ha B hb x h
  exact cell (D.meet A ha B hb ⟨x,h⟩) x h

theorem hasVertex (C : Set (Vec ι)) (hC : C ∈ P) : (C ∩ vertices P).Nonempty := by
  obtain ⟨x,hx⟩ := D.inhabited _ hC
  have h := D.hull C hC x hx
  clear hx
  induction h with
  | base a => exact ⟨_,a⟩
  | combine _ _ _ _ a _ => exact a

theorem frame [DecidableEq ι] (U : UnitEdges P) : Frame P := by
  obtain ⟨C,hC,_⟩ := D.cover 0
  obtain ⟨v,_,hv⟩ := D.hasVertex C hC
  refine ⟨D.cover,D.meets,D.finiteVertices,D.generates,⟨v,hv⟩,?_⟩
  intro i
  obtain ⟨u,hu,hw,s⟩ := U i
  have eq (t : ℝ) : t • spike i 1 = spike i t := by
    funext j
    by_cases e : j = i <;> simp [spike,e]
  simp only [eq] at s
  refine ⟨u,hu,hw,s,?_⟩
  intro t l r middle
  by_contra ne
  have a : mix u (u+spike i 1) t ∈ ({u+spike i t} : Set (Vec ι)) := by
    simp [mix,eq]
  have p := D.face _ s _ middle u ⟨0,le_rfl,zero_le_one,by simp [show spike i 0 = 0 by
    funext j; simp [spike]]⟩ _ ⟨1,zero_le_one,le_rfl,rfl⟩ _ (lt_of_le_of_ne l (Ne.symm ne)) r a
  have e := congrFun (Set.mem_singleton_iff.mp p) i
  simp [spike] at e
  linarith
end ComplexData
end Minkowski
