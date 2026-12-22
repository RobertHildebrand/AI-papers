import BSelect
import BTransfer
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def pointZ (a : J → J → ℤ) (b : J → ℤ) {q : J → ℕ} (x : Pts q) :=
  b + ∑ i, ((x i).val : ℤ) • a i
def gridZ (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ) :=
  (univ : Finset (Pts q)).image (pointZ a b)
def addZ (A P : Finset (J → ℤ)) :=
  (A ×ˢ P).image fun z => z.1+z.2
omit [Fintype J] [DecidableEq J] in
theorem vadd (x y : J → ℤ) : vec (x+y) = vec x + vec y := by
  ext; simp [vec]
omit [Fintype J] [DecidableEq J] in
theorem vinj : Function.Injective (vec (N:=J)) := by
  intro x y he
  ext i; exact_mod_cast (show (x i:ℝ) = y i from congrFun he i)
omit [DecidableEq J] in
theorem real_sum (A P : Finset (J → ℤ)) :
    sums (A.image vec) (P.image vec) = (addZ A P).image vec := by
  ext z
  simp only [sums,addZ,mem_image,mem_product,Prod.exists]
  constructor
  · rintro ⟨_,_,⟨⟨x,hx,rfl⟩,y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,⟨x,y,⟨hx,hy⟩,rfl⟩,vadd x y⟩
  · rintro ⟨_,⟨x,y,⟨hx,hy⟩,rfl⟩,rfl⟩
    exact ⟨vec x,vec y,⟨⟨x,hx,rfl⟩,y,hy,rfl⟩,(vadd x y).symm⟩

theorem real_grid (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ) :
    (gridZ a b q).image vec = (rect q).image (fun x => vec b + lin a x) := by
  unfold gridZ rect
  rw [image_image,image_image]
  ext y
  simp only [mem_image,mem_univ,true_and]
  apply exists_congr
  intro x
  have he : vec (pointZ a b (q:=q) x) = vec b + lin a (fun i => ((x i).val:ℝ)) := by
    rw [pointZ,vadd,lin_eval]
    apply congrArg (vec b + ·)
    ext j
    simp [vec,sum_apply]
  simp only [Function.comp_apply,he]

theorem grid_eq (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ) (ha : Function.Bijective (lin a)) :
    (gridZ a b q).card = ∏ i, q i ∧
    vnum ((gridZ a b q).image vec) = vnum (rect q) := by
  rw [← card_image_of_injective _ vinj,real_grid,card_image_of_injective]
  · exact ⟨rect_card q,affine_grid (LinearEquiv.ofBijective (lin a) ha) (vec b)⟩
  · exact fun _ _ h => ha.1 (add_left_cancel h)

omit [DecidableEq J] in
theorem stop_exists (A : Finset (J → ℤ)) (r : ℕ) (hr : 0 < r) :
    ∃ T : ℕ, Set.InjOn (red (r*2^T)) (A : Set (J → ℤ)) := by
  let M := A.sup (fun x => A.sup fun y => univ.sup fun i => (x i - y i).natAbs)
  refine ⟨M,?_⟩
  intro x hx y hy h
  ext i
  have le : (x i - y i).natAbs ≤ M := le_trans
    (le_sup (f:=fun j => (x j-y j).natAbs) (mem_univ i))
    ((le_sup (f:=fun z => univ.sup fun j => (x j-z j).natAbs) hy).trans
      (le_sup (f:=fun z => A.sup fun w => univ.sup fun j => (z j-w j).natAbs) hx))
  have lt : M < r*2^M := Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_left _ hr)
  by_contra ne
  have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) (r*2^M)).mp (congrFun h.symm i)
  have hn := Int.natAbs_le_of_dvd_ne_zero dv (sub_ne_zero.mpr ne)
  rw [Int.natAbs_natCast] at hn
  exact lt.not_ge (hn.trans le)
end Body
