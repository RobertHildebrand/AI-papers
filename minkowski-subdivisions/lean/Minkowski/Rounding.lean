import Minkowski.Braid
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
namespace Minkowski
namespace Rounding
/-- Holds for every sufficiently small positive argument. -/
def Small (P : ℝ → Prop) := ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → P t

theorem Small.and {P Q : ℝ → Prop} (h : Small P) (g : Small Q) :
    Small (fun t => P t ∧ Q t) := by
  obtain ⟨a,ha,p⟩ := h
  obtain ⟨b,hb,q⟩ := g
  exact ⟨min a b,lt_min ha hb,fun t ht e =>
    ⟨p t ht (lt_of_lt_of_le e (min_le_left _ _)),q t ht (lt_of_lt_of_le e (min_le_right _ _))⟩⟩

theorem Small.all {ι : Type*} [Fintype ι] {P : ℝ → ι → Prop}
    (h : ∀ i, Small (fun t => P t i)) : Small (fun t => ∀ i, P t i) := by
  classical
  have H (s : Finset ι) : Small (fun t => ∀ i ∈ s, P t i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | insert a s _ ih => simpa using (h a).and ih
  simpa using H Finset.univ

theorem int_small {d : ℝ} (hd : |d| < 1) {n : ℤ} (e : d = n) : d = 0 := by
  rw [e] at hd ⊢
  have a : -1 < n := by exact_mod_cast (abs_lt.mp hd).1
  have b : n < 1 := by exact_mod_cast (abs_lt.mp hd).2
  rw [show n = 0 by omega,Int.cast_zero]

theorem perturb {x d : ℝ} (hd : |d| < 1) (fixed : ∀ n : ℤ, x = n → d = 0) :
    Small (fun t => Near x (x+t*d)) := by
  by_cases p : ∃ n : ℤ, x = n
  · obtain ⟨n,e⟩ := p
    exact ⟨1,by norm_num,fun _ _ _ => by simp [fixed n e,Near.refl]⟩
  have a : (⌊x⌋:ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (fun e => p ⟨_,e.symm⟩)
  have b : x < (⌈x⌉:ℝ) := lt_of_le_of_ne (Int.le_ceil x) (fun e => p ⟨_,e⟩)
  refine ⟨min (x-⌊x⌋) (⌈x⌉-x),lt_min (by linarith) (by linarith),?_⟩
  intro t ht h n
  obtain ⟨l,u⟩ := lt_min_iff.mp h
  obtain ⟨m,q⟩ := abs_lt.mp hd
  constructor
  · intro e
    have s := (Int.cast_le (R:=ℝ)).mpr (Int.ceil_le.mpr e)
    nlinarith
  · intro e
    have s := (Int.cast_le (R:=ℝ)).mpr (Int.le_floor.mpr e)
    nlinarith

variable {ι : Type*} [Fintype ι]
theorem face_small (x d : Vec ι) (N : ℕ) (f : ι → ℤ)
    (eq : ∀ i, d i = N*x i - f i) (bd : ∀ i, |d i| < 1/2) :
    Small (fun t => (fun i => x i + t*d i) ∈ BraidFace x) := by
  change Small (fun t => (∀ i, Near (x i) (x i + t*d i)) ∧
    ∀ i j, Near (x i - x j) (x i + t*d i - (x j + t*d j)))
  apply Small.and
  · apply Small.all
    intro i
    apply perturb (by linarith [bd i])
    intro n hn
    apply int_small (by linarith [bd i]) (n := (N:ℤ)*n - f i)
    rw [eq,hn]; push_cast; rfl
  · apply Small.all
    intro i
    apply Small.all
    intro j
    have a := abs_lt.mp (bd i)
    have b := abs_lt.mp (bd j)
    have h : |d i - d j| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have fix (n : ℤ) (e : x i - x j = n) : d i - d j = 0 := by
      apply int_small h (n := (N:ℤ)*n - (f i - f j))
      rw [eq,eq]; push_cast; rw [← e]; ring
    convert perturb h fix using 1
    funext t
    rw [show x i + t*d i - (x j + t*d j) = x i - x j + t*(d i-d j) by ring]

theorem forced {x y : Vec ι} (v : BraidVertex x y) (N : ℕ) (f g : ι → ℤ)
    (a : ∀ i, |N*x i - f i| < 1/4) (b : ∀ i, |N*y i - g i| < 1/4) :
    (∀ i, (N:ℝ)*x i = f i) ∧ (∀ i, (N:ℝ)*y i = g i) := by
  let d : Vec ι := fun i => N*x i - f i
  let e : Vec ι := fun i => N*y i - g i
  have A := face_small x d N f (fun _ => rfl) (fun i => by unfold d; linarith [a i])
  have B := face_small y e N g (fun _ => rfl) (fun i => by unfold e; linarith [b i])
  have C := face_small (x+y) (d+e) N (f+g)
    (by intro i; simp [d,e]; ring) (by
      intro i
      simp only [Pi.add_apply,d,e]
      apply abs_lt.mpr
      constructor <;> linarith [abs_lt.mp (a i),abs_lt.mp (b i)])
  obtain ⟨δ,hδ,h⟩ := (A.and B).and C
  let t := δ/2
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨⟨p,q⟩,r⟩ := h t ht (by unfold t; linarith)
  let u : Vec ι := fun i => x i + t*d i
  let w : Vec ι := fun i => y i + t*e i
  have eq : (u,w) ∈ Ext (BraidFace x) (BraidFace y) (BraidFace (x+y)) := by
    refine ⟨p,q,?_⟩
    change u+w ∈ BraidFace (x+y)
    convert r using 1
    funext i
    simp [u,w]; ring
  rw [v,Set.mem_singleton_iff,Prod.mk.injEq] at eq
  constructor
  · intro i
    have k : x i + t*d i = x i := congrFun eq.1 i
    exact sub_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp k)).resolve_left ht.ne')
  · intro i
    have k : y i + t*e i = y i := congrFun eq.2 i
    exact sub_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp k)).resolve_left ht.ne')
end Rounding
end Minkowski
