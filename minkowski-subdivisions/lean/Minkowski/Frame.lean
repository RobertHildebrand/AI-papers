import Minkowski.Vertices
import Mathlib.Tactic.Abel
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def vertices (P : Set (Set (Vec ι))) : Set (Vec ι) := {x | {x} ∈ P}
noncomputable def spike (i : ι) (t : ℝ) : Vec ι := fun j => if j = i then t else 0
def axis (i : ι) : Set (Vec ι) := Set.range (spike i)
def free (s : Finset ι) : Set (Vec ι) := {x | ∀ j, j ∉ s → x j = 0}

/-- The input basis consists of actual edges, based at possibly distinct
vertices. Coordinates have been chosen in that basis. -/
structure Frame (P : Set (Set (Vec ι))) : Prop where
  cover : Covers P
  meet : Meets P
  finite : LocallyFinitePoints (vertices P)
  gen : Generates (vertices P)
  nonempty : (vertices P).Nonempty
  edges : ∀ i, ∃ u ∈ vertices P, u + spike i 1 ∈ vertices P ∧
    {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ u + spike i t = x} ∈ P ∧
    ∀ t : ℝ, 0 ≤ t → t < 1 → u + spike i t ∈ vertices P → t = 0

variable {P : Set (Set (Vec ι))}
omit [Fintype ι] [DecidableEq ι] in
theorem add_vertices (ha : AddClosed P) : Closed (vertices P) := by
  intro x hx y hy
  have h := ha {x} hx {y} hy
  rw [Set.singleton_add_singleton,point] at h
  exact h

omit [Fintype ι] in
theorem spike_add (i : ι) (x y : ℝ) : spike i x + spike i y = spike i (x+y) := by
  funext j
  by_cases h : j = i <;> simp [spike,h]

variable (F : Frame P) (A : AddClosed P)
include F A

omit [Fintype ι] in
theorem Frame.group : (0 : Vec ι) ∈ vertices P ∧ ∀ v ∈ vertices P, -v ∈ vertices P :=
  vertex_group (add_vertices A) F.finite F.gen F.nonempty

omit [Fintype ι] in
theorem Frame.intSpike (i : ι) (n : ℤ) : spike i n ∈ vertices P := by
  obtain ⟨u,hu,he,_⟩ := F.edges i
  have add := add_vertices A
  have base : spike i 1 ∈ vertices P := by
    simpa using add _ ((F.group A).2 u hu) _ he
  have nat (m : ℕ) : spike i m ∈ vertices P := by
    convert add.times (F.group A).1 base m using 1
    funext j
    by_cases h : j = i <;> simp [spike,h]
  cases n with
  | ofNat m => simpa using nat m
  | negSucc m =>
    convert (F.group A).2 _ (nat (m+1)) using 1
    funext j
    by_cases h : j = i <;> simp [spike,h]

omit [Fintype ι] in theorem Frame.axes (i : ι) : Tiled P (axis i) := by
  obtain ⟨u,hu,_,edge,_⟩ := F.edges i
  rintro _ ⟨t,rfl⟩
  let z := spike i (⌊t⌋ : ℝ)
  let b := -u + z
  have hb : b ∈ vertices P := add_vertices A _ ((F.group A).2 u hu) _ (F.intSpike A i ⌊t⌋)
  have plus := A _ edge {b} hb
  have e (r : ℝ) : u + spike i r + b = spike i (r + (⌊t⌋ : ℝ)) := by
    rw [← spike_add]
    dsimp [b,z]
    abel
  obtain ⟨C,hC,hx,sub⟩ := plus (spike i t) ⟨u + spike i (Int.fract t),
    ⟨Int.fract t,Int.fract_nonneg t,(Int.fract_lt_one t).le,rfl⟩,b,rfl,
    (e _).trans (congrArg (spike i) (Int.fract_add_floor t))⟩
  refine ⟨C,hC,hx,fun y hy => ?_⟩
  obtain ⟨_,⟨r,_,_,rfl⟩,_,rfl,rfl⟩ := sub hy
  exact ⟨_,(e r).symm⟩

omit [Fintype ι] in theorem Frame.spaces (s : Finset ι) : Tiled P (free s) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : free (∅ : Finset ι) = {0} := by
      ext x
      simp [free,funext_iff]
    rw [e,point]
    exact (F.group A).1
  | @insert i s hi ih =>
    convert ih.plus (F.axes A i) A using 1
    ext x
    constructor
    · intro hx
      refine ⟨x-spike i (x i),?_,spike i (x i),⟨x i,rfl⟩,sub_add_cancel _ _⟩
      intro j hj
      by_cases e : j = i
      · simp [e,spike]
      simp [spike,e,hx j (by simp [e,hj])]
    · rintro ⟨y,hy,_,⟨t,rfl⟩,rfl⟩ j hj
      simp at hj
      simp [spike,hj.1,hy j hj.2]

theorem Frame.coordZero (i : ι) : Tiled P (Level i 0) := by
  convert F.spaces A (Finset.univ.erase i) using 1
  ext x
  simp [Level,free]

theorem Frame.level {v : Vec ι} (hv : v ∈ vertices P) (i : ι) :
    Tiled P (Level i (v i)) := by
  convert (F.coordZero A i).plus (cell (show {v} ∈ P from hv)) A using 1
  ext x
  constructor
  · intro h
    exact ⟨x-v,show x i - v i = 0 from sub_eq_zero.mpr h,v,rfl,sub_add_cancel _ _⟩
  · rintro ⟨y,(hy : y i = 0),w,hw,rfl⟩
    change w = v at hw; subst w
    change y i + v i = v i
    simp [hy]

theorem Frame.grid : Grid P := by
  refine ⟨F.cover,F.meet,A,F.coordZero A,?_⟩
  intro v
  constructor
  · intro hv i
    obtain ⟨u,hu,_,_,primitive⟩ := F.edges i
    have hx : spike i (v i) ∈ vertices P := by
      have h := (F.level A (v := v) hv i).meet (F.axes A i) F.meet
      have e : Level i (v i) ∩ axis i = {spike i (v i)} := by
        ext x
        constructor
        · rintro ⟨h,⟨t,rfl⟩⟩
          have he : t = v i := by simpa [Level,spike] using h
          rw [he]; rfl
        · rintro rfl
          exact ⟨by simp [Level,spike],⟨_,rfl⟩⟩
      rw [e,point] at h
      exact h
    have hf : spike i (Int.fract (v i)) ∈ vertices P := by
      have h := add_vertices A _ hx _ (F.intSpike A i (-⌊v i⌋))
      rw [spike_add,Int.cast_neg,← sub_eq_add_neg] at h
      exact h
    have q := primitive _ (Int.fract_nonneg _) (Int.fract_lt_one _) (add_vertices A _ hu _ hf)
    exact ⟨⌊v i⌋,by simpa [q] using Int.self_sub_fract (v i)⟩
  · intro hv
    have h : Tiled P {x : Vec ι | ∀ i, x ∈ Level i (v i)} := by
      apply tiled_all F.meet F.cover
      intro i
      obtain ⟨n,hn⟩ := hv i
      simpa [spike,hn] using F.level A (F.intSpike A i n) i
    have e : {x : Vec ι | ∀ i, x ∈ Level i (v i)} = {v} := by
      ext x
      simp [Level,funext_iff]
    rwa [e,point] at h
end Minkowski
