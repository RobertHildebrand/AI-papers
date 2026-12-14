import Minkowski.Frame
import Minkowski.Products
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι]
noncomputable def lin (a x : Vec ι) : ℝ := ∑ i, a i * x i
def carried (P : Set (Set (Vec ι))) (x : Vec ι) := {y | ∀ C ∈ P, x ∈ C → y ∈ C}
noncomputable def mix (x y : Vec ι) (t : ℝ) : Vec ι := x + t • (y-x)
def SegConvex (C : Set (Vec ι)) :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → mix x y t ∈ C

/-- A separating facet is supplied by a cell and its affinely spanning vertices. -/
def Facet (P : Set (Set (Vec ι))) (a v : Vec ι) :=
  v ∈ vertices P ∧ ∃ D ∈ P, v ∈ D ∧ (∀ x ∈ D, lin a x = lin a v) ∧
    ∀ x ∈ Wall a, x ∈ Submodule.span ℝ ((fun w => w-v) '' (D ∩ vertices P))

structure Geometry (P : Set (Set (Vec ι))) : Prop where
  convex : ∀ C ∈ P, SegConvex C
  face : ∀ C ∈ P, ∀ D ∈ P, ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ,
    0 < t → t < 1 → mix x y t ∈ D → y ∈ D
  carrier : ∀ x, carried P x ∈ P
  realized : ∀ C ∈ P, ∃ x, carried P x = C
  separates : ∀ C ∈ P, ∀ y ∉ C, ∃ a v, Facet P a v ∧
    (∀ x ∈ C, lin a x ≤ lin a v) ∧ lin a v < lin a y

variable {P : Set (Set (Vec ι))}

theorem lin_sub (a x y : Vec ι) : lin a (x-y) = lin a x - lin a y := by
  simp [lin,mul_sub,Finset.sum_sub_distrib]
theorem lin_add (a x y : Vec ι) : lin a (x+y) = lin a x + lin a y := by
  simp [lin,mul_add,Finset.sum_add_distrib]

def Inside (P : Set (Set (Vec ι))) (a x : Vec ι) :=
  ∃ C ∈ P, x ∈ C ∧ C ⊆ Wall a

theorem Inside.plus (ha : AddClosed P) {a x y : Vec ι}
    (h : Inside P a x) (g : Inside P a y) : Inside P a (x+y) := by
  obtain ⟨I,hi,xi,si⟩ := h
  obtain ⟨J,hj,yj,sj⟩ := g
  obtain ⟨C,hc,p,s⟩ := ha _ hi _ hj _ ⟨x,xi,y,yj,rfl⟩
  refine ⟨C,hc,p,fun z hz => ?_⟩
  obtain ⟨u,hu,v,hv,rfl⟩ := s hz
  change lin a (u+v) = 0
  rw [lin_add,show lin a u = 0 from si hu,show lin a v = 0 from sj hv,add_zero]

theorem facet_wall (G : Grid P) (H : Geometry P) {a v : Vec ι}
    (f : Facet P a v) : Tiled P (Wall a) := by
  obtain ⟨hv,D,hD,vd,hlin,hspan⟩ := f
  have zero : Inside P a 0 :=
    ⟨{0},(G.lattice 0).2 (fun i => ⟨0,by simp⟩),rfl,by
      rintro x rfl; simp [Wall]⟩
  have negV : {-v} ∈ P := by
    apply (G.lattice _).2
    intro i
    obtain ⟨n,hn⟩ := (G.lattice v).1 hv i
    exact ⟨-n,by simp [hn]⟩
  intro x hx
  suffices h : ∀ t : ℝ, Inside P a (t • x) by
    simpa only [one_smul,Inside] using h 1
  have hx2 := hspan x hx; clear hx; induction hx2 using Submodule.span_induction with
  | zero => simpa using (fun _ : ℝ => zero)
  | add u w _ _ h g =>
    intro t
    rw [smul_add]
    exact Inside.plus G.add (h t) (g t)
  | smul c u _ h =>
    intro t
    rw [← mul_smul]
    exact h _
  | mem z hz =>
    obtain ⟨w,⟨wd,wv⟩,rfl⟩ := hz
    intro t
    have integer : {(⌊t⌋ : ℝ) • (w-v)} ∈ P := by
      apply (G.lattice _).2
      intro i
      obtain ⟨m,hm⟩ := (G.lattice w).1 wv i
      obtain ⟨n,hn⟩ := (G.lattice v).1 hv i
      exact ⟨⌊t⌋*(m-n),by simp [hm,hn]⟩
    have hsub : Tiled P (D + {-v} + {(⌊t⌋ : ℝ) • (w-v)}) :=
      (G.add _ hD _ negV).plus (cell integer) G.add
    have pointIn : t • (w-v) ∈ D + {-v} + {(⌊t⌋ : ℝ) • (w-v)} := by
      refine ⟨mix v w (Int.fract t) + -v,⟨_,H.convex _ hD _ vd _ wd _
        (Int.fract_nonneg t) (Int.fract_lt_one t).le,_,rfl,rfl⟩,_,rfl,?_⟩
      change v + Int.fract t • (w-v) + -v + (⌊t⌋:ℝ) • (w-v) = _
      rw [add_right_comm v,add_neg_cancel,zero_add,← add_smul,Int.fract_add_floor]
    obtain ⟨C,hc,p,sub⟩ := hsub _ pointIn
    refine ⟨C,hc,p,fun y hy => ?_⟩
    obtain ⟨_,⟨u,hu,b,hb,rfl⟩,q,hq,rfl⟩ := sub hy
    change b = -v at hb
    change q = (⌊t⌋:ℝ) • (w-v) at hq
    subst b; subst q
    have scale : lin a ((⌊t⌋:ℝ) • (w-v)) = (⌊t⌋:ℝ) * lin a (w-v) := by
      unfold lin
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul]
      ring
    change lin a (u + -v + (⌊t⌋:ℝ) • (w-v)) = 0
    rw [← sub_eq_add_neg, lin_add,scale,lin_sub,lin_sub,hlin u hu,hlin w wd]
    ring

theorem no_cross (H : Geometry P) {x y : Vec ι} (hy : y ∈ carried P x)
    (f : Vec ι → ℝ) (aff : ∀ t, f (mix x y t) = f x + t * (f y - f x))
    (m : ℝ) (h : Tiled P {z | f z = m}) (hx : f x ≤ m) : f y ≤ m := by
  rcases hx.eq_or_lt with e|e
  · obtain ⟨C,c,p,s⟩ := h x e
    exact le_of_eq (show f y = m from s (hy _ c p))
  by_contra! hgt
  let t := (m-f x)/(f y-f x)
  have pos : 0 < f y - f x := by linarith
  have ht : 0 < t := div_pos (by linarith) pos
  have lt : t < 1 := (div_lt_one pos).mpr (by linarith)
  have he : f (mix x y t) = m := by
    unfold t; rw [aff,show (m-f x)/(f y-f x) * (f y-f x) = m-f x from
      div_mul_cancel₀ _ pos.ne']
    ring
  obtain ⟨D,d,p,s⟩ := h _ he
  have eq : f y = m := s (H.face _ (H.carrier x) _ d x (fun _ _ u => u) y hy t ht lt p)
  linarith
end Minkowski
