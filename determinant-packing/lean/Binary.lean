import Mathlib.Analysis.Convex.Extreme
import Cover
import Corner
import Base
open Dyadic Finset Set Delta
noncomputable section
namespace Binary
variable {n : ℕ} {G : Type} [AddCommGroup G] {φ : Vec n →+ G} {t : G} {s : Vec n}
def point (a : Vec n) : V n := fun i => a i
def X (φ : Vec n →+ G) (t : G) := {a | φ a = t ∧ Set.InjOn φ (Set.Iic a)}
def hull (φ : Vec n →+ G) (t : G) := convexHull ℝ (point '' {a | φ a = t})

theorem bits (two : ∀ g : G, g+g=0) (hs : s ∈ X φ t) (i : Fin n) : s i ≤ 1 := by
  by_contra! h
  let u : Vec n := fun j => if j=i then 1 else 0
  have le : u+u ≤ s := by
    intro j
    simp only [Pi.add_apply,u]
    split
    · next e => subst j; omega
    · omega
  have e : u+u = 0 := hs.2 le (show (0:Vec n) ≤ s from fun _ => Nat.zero_le _)
    (by rw [map_zero,map_add,two])
  simpa [u] using congrFun e i

lemma reduce (two : ∀ g : G, g+g=0) (hs : s ∈ X φ t)
    {a : Vec n} (ha : φ a = t) (off : ∀ i, s i = 0 → a i = 0) : s ≤ a := by
  let b : Vec n := fun i => a i % 2
  let u : Vec n := fun i => a i / 2
  have e : a = b + (u+u) := by
    ext i
    simp only [Pi.add_apply,b,u]
    omega
  have le : b ≤ s := by
    intro i
    change a i % 2 ≤ s i
    by_cases h : s i = 0
    · simp [off i h]
    omega
  have he : φ b = φ s := by
    rw [hs.1,← ha]
    conv_rhs => rw [e,map_add,map_add,two,add_zero]
  have eq : b = s := hs.2 le (le_refl s) he
  exact eq ▸ (show b ≤ a from fun i => Nat.mod_le _ _)

def offsum (s : Vec n) (y : V n) := ∑ i ∈ univ.filter (fun i => s i = 0), y i

lemma blend (s : Vec n) (y z : V n) (a b : ℝ) :
    offsum s (a • y + b • z) = a * offsum s y + b * offsum s z := by
  simp [offsum,Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,Finset.mul_sum]

theorem face (two : ∀ g : G, g+g=0) (hs : s ∈ X φ t) :
    hull φ t ⊆ {y | 0 ≤ offsum s y ∧ (offsum s y = 0 → point s ≤ y)} := by
  apply convexHull_min
  · rintro _ ⟨a,ha,rfl⟩
    have nn (i : Fin n) (_ : i ∈ univ.filter fun j => s j = 0) :
        0 ≤ point a i := Nat.cast_nonneg _
    refine ⟨sum_nonneg nn,fun e => ?_⟩
    have le := reduce two hs (show φ a = t from ha) (by
      intro i hi
      have h := (sum_eq_zero_iff_of_nonneg nn).mp e i (mem_filter.mpr ⟨mem_univ _,hi⟩)
      exact_mod_cast (show (a i : ℝ) = 0 from h))
    exact fun i => Nat.cast_le.mpr (le i)
  rintro y ⟨hy,fy⟩ z ⟨hz,fz⟩ a b ha hb eq
  change 0 ≤ offsum s (a • y + b • z) ∧ _
  constructor
  · rw [blend]
    exact add_nonneg (mul_nonneg ha hy) (mul_nonneg hb hz)
  intro e
  rw [blend] at e
  rcases ha.eq_or_lt with h|h
  · subst a
    have one : b=1 := by linarith
    rw [one,zero_smul,zero_add,one_smul]
    exact fz (by simpa [one] using e)
  rcases hb.eq_or_lt with k|k
  · subst b
    have one : a=1 := by linarith
    rw [one,zero_smul,add_zero,one_smul]
    exact fy (by simpa [one] using e)
  have y0 : offsum s y = 0 := by nlinarith
  have z0 : offsum s z = 0 := by nlinarith
  intro i
  change point s i ≤ a * y i + b * z i
  exact (show point s i = a * point s i + b * point s i by rw [← add_mul a b (point s i),eq,one_mul (point s i)]).le.trans
    (add_le_add (mul_le_mul_of_nonneg_left (fy y0 i) ha) (mul_le_mul_of_nonneg_left (fz z0 i) hb))

theorem vertices (two : ∀ g : G, g+g=0) (φ : Vec n →+ G) (t : G) :
    (hull φ t).extremePoints ℝ = point '' X φ t := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,hs,rfl⟩ := extremePoints_convexHull_subset hx
    refine ⟨s,⟨hs,(Corners.midpoint φ s).mp ?_⟩,rfl⟩
    intro a b ha hb sum
    have eq := (mem_extremePoints_iff_left.mp hx).2 (point a)
      (subset_convexHull ℝ _ ⟨a,ha.trans hs,rfl⟩) (point b)
      (subset_convexHull ℝ _ ⟨b,hb.trans hs,rfl⟩) (by
        refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
        ext i
        have h : a i + b i = s i + s i := congrFun sum i
        have e : (a i:ℝ)+b i = s i + (s i:ℝ) := by exact_mod_cast h
        simp only [point,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        linarith)
    exact funext fun i => Nat.cast_injective (R := ℝ) (congrFun eq i)
  rintro ⟨s,hs,rfl⟩
  refine ⟨subset_convexHull ℝ _ ⟨s,hs.1,rfl⟩,?_⟩
  rintro y hy z hz ⟨a,b,ha,hb,eq,e⟩
  obtain ⟨ny,fy⟩ := face two hs hy
  obtain ⟨nz,fz⟩ := face two hs hz
  have h : offsum s (point s) = 0 := sum_eq_zero fun i hi => by
    simp [point,(mem_filter.mp hi).2]
  rw [← e,blend] at h
  have ly := fy (by nlinarith)
  have lz := fz (by nlinarith)
  ext i
  have he : a*y i + b*z i = point s i := congrFun e i
  have q := congrArg (fun c => c * point s i) eq
  change (a+b)*point s i = 1*point s i at q
  nlinarith [ly i,lz i]

theorem count [Fintype G] [DecidableEq G] (two : ∀ g : G, g+g=0)
    (φ : Vec n →+ G) (t : G) :
    (X φ t).Finite ∧ ((X φ t).ncard:ℝ) ≤ (Fintype.card G:ℝ)*(5/4:ℝ)^n := by
  have fin : (X φ t).Finite := (Dyadic.box (fun _ : Fin n => 1)).finite_toSet.subset
    (fun _ h => Dyadic.mem.mpr fun i => by simpa using Nat.lt_succ_of_le (bits two h i))
  refine ⟨fin,?_⟩
  have eq (s : Vec n) (hs : s ∈ X φ t) : ↑(box s) = Set.Iic s := by
    ext a
    change a ∈ box s ↔ a ≤ s
    rw [Dyadic.mem]
    apply forall_congr'
    intro i
    have h := bits two hs i
    rcases (show s i = 0 ∨ s i = 1 by omega) with e|e <;> simp [e]
  rw [← fin.coe_toFinset,ncard_coe_finset]
  have h := injective_count φ t fin.toFinset id 1
    (fun _ h => (fin.mem_toFinset.mp h).1)
    (fun s h => by rw [id_eq,← Finset.mem_coe,eq s (fin.mem_toFinset.mp h)]; exact Set.mem_Iic.mpr le_rfl)
    (fun _ h => bits two (fin.mem_toFinset.mp h))
    (fun s h => by rw [id_eq,eq s (fin.mem_toFinset.mp h)]; exact (fin.mem_toFinset.mp h).2)
  norm_num at h
  exact h

#print axioms vertices
#print axioms count
end Binary
