import PShear
import PFinish
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

def sample (n : ℕ) (p : Fin (n+1) × Fin (n^2+1)) : Plane :=
  point p.1.val (((n:ℝ)^2+1)*p.1.val+p.2.val)

def shear_set (n : ℕ) := univ.image (sample n)

theorem shear_integral (n : ℕ) (x : Plane) (hx : x ∈ shear_set n) :
    ∃ y : Option Unit → ℤ, vec y = x := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  refine ⟨fun i => if i = none then ((n:ℤ)^2+1)*p.1.val+p.2.val else p.1.val,?_⟩
  ext i
  cases i <;> simp [vec,sample,point]

theorem shear_sub (n : ℕ) (x : Plane) (hx : x ∈ shear_set n) : strip n x := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  refine ⟨p.1.val,by simp [sample,point],?_⟩
  have h : (p.2.val:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast (show p.2.val ≤ n^2 by omega)
  simp only [sample,point,if_true,Int.cast_natCast]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) p.2.val]

theorem shear_curve (n : ℕ) (i : Fin (n+1)) : curve n i ∈ shear_set n := by
  have hi : i.val^2 ≤ n^2 := Nat.pow_le_pow_left (show i.val ≤ n by omega) 2
  let k : Fin (n^2+1) := ⟨n^2-i.val^2,by omega⟩
  refine mem_image.mpr ⟨(i,k),mem_univ _,?_⟩
  unfold sample curve
  simp only [k,Nat.cast_sub hi,Nat.cast_pow]
  rw [← add_sub_assoc]

theorem slope_upper (n : ℕ) : cap (chart none false) (shear_set n) ≤ n+1 := by
  obtain ⟨B,sub,w,e⟩ := best (chart none false) (shear_set n)
  let f : Plane → ℝ := fun x => x (some ())
  have inj : Set.InjOn f (B : Set Plane) := by
    intro x hx y hy he
    by_contra ne
    obtain ⟨t,ht,ht'⟩ := w x hx
    obtain ⟨s,hs,hs'⟩ := w y hy
    have h := ht' y hy ne
    have g := hs' x hx (Ne.symm ne)
    change x (some ()) = y (some ()) at he
    rw [pair,pair,(intrinsicInterior_subset ht).1,he,one_mul,one_mul] at h
    rw [pair,pair,(intrinsicInterior_subset hs).1,he,one_mul,one_mul] at g
    linarith
  have inc : B.image f ⊆ (range (n+1)).image (fun k : ℕ => (k:ℝ)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image.mpr ⟨p.1.val,mem_range.mpr p.1.isLt,by simp [f,sample,point]⟩
  rw [← e,← card_image_of_injOn inj]
  exact (card_le_card inc).trans (card_image_le.trans (by simp))

theorem shear_gap (n : ℕ) (D : Set Plane) (hd : D ⊆ chart none true)
    (hi : (intrinsicInterior ℝ D).Nonempty) :
    cap (chart none false) (shear_set n) = n+1 ∧ cap D (shear_set n) = 1 := by
  have hn : (shear_set n).Nonempty := ⟨_,shear_curve n ⟨0,by omega⟩⟩
  exact ⟨(slope_upper n).antisymm (many n _ (shear_curve n)),
    (restricted_one n _ (shear_sub n) D hd).antisymm (cap_pos hi hn)⟩
end Param
