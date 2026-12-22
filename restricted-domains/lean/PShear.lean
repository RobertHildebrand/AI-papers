import PCap
import PChart
open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Param
open Grid Body
set_option maxHeartbeats 1200000
variable {J N : Type} [Fintype J] [Fintype N]

abbrev Plane := Option Unit → ℝ
def point (u v : ℝ) : Plane := fun i => if i = none then v else u
def strip (n : ℕ) (x : Plane) :=
  ∃ k : ℤ, x (some ()) = (k:ℝ) ∧
    0 ≤ x none - ((n:ℝ)^2+1)*k ∧ x none - ((n:ℝ)^2+1)*k ≤ (n:ℝ)^2

theorem pair (t x : Plane) : form t x = t none*x none + t (some ())*x (some ()) := by
  change (∑ i, t i * x i) = _
  simp [Fintype.sum_option]

theorem order (n : ℕ) (x y : Plane) (hx : strip n x) (hy : strip n y)
    (t : Plane) (ht : t ∈ chart none true) (h : form t y < form t x) :
    x none > y none := by
  obtain ⟨k,hk,lk,uk⟩ := hx
  obtain ⟨l,hl,ll,ul⟩ := hy
  have hpos := ht.2 rfl (some ())
  rw [pair,pair,ht.1,hl,hk,one_mul,one_mul] at h
  by_contra! he
  have kl : l < k := by
    by_contra! hh
    have cc : (k:ℝ) ≤ l := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_left cc hpos]
  have cc : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
  have hh := mul_le_mul_of_nonneg_left cc (by positivity : 0 ≤ (n:ℝ)^2+1)
  linarith

theorem restricted_one (n : ℕ) (S : Finset Plane) (hs : ∀ x ∈ S, strip n x)
    (D : Set Plane) (hd : D ⊆ chart none true) : cap D S ≤ 1 := by
  obtain ⟨B,sub,w,e⟩ := best D S
  rw [← e,card_le_one]
  intro x hx y hy
  by_contra ne
  obtain ⟨t,ht,h⟩ := w x hx
  obtain ⟨v,hv,g⟩ := w y hy
  exact (order n x y (hs _ (sub hx)) (hs _ (sub hy)) t (hd (intrinsicInterior_subset ht))
    (h _ hy ne)).not_ge (order n y x (hs _ (sub hy)) (hs _ (sub hx)) v
      (hd (intrinsicInterior_subset hv)) (g _ hx (Ne.symm ne))).le

def curve (n : ℕ) (i : Fin (n+1)) : Plane :=
  point i.val (((n:ℝ)^2+1)*i.val+(n:ℝ)^2-(i.val:ℝ)^2)

theorem curve_in (n : ℕ) (i : Fin (n+1)) : strip n (curve n i) := by
  refine ⟨i.val,by simp [curve,point],?_⟩
  simp only [curve,point,if_true,Int.cast_natCast]
  have h : (i.val:ℝ) ≤ n := by exact_mod_cast (show i.val ≤ n by omega)
  constructor <;> nlinarith [sq_nonneg (i.val:ℝ)]

theorem many (n : ℕ) (S : Finset Plane) (hs : ∀ i, curve n i ∈ S) :
    n+1 ≤ cap (chart none false) S := by
  let B := univ.image (curve n)
  have inj : Function.Injective (curve n) := by
    intro i j e
    have h := congrFun e (some ())
    simpa [curve,point,Fin.ext_iff] using h
  have size : B.card = n+1 := by unfold B; rw [card_image_of_injective _ inj];simp
  rw [← size]
  apply cap_le
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hs i
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  let t := point (2*i.val-((n:ℝ)^2+1)) 1
  refine ⟨t,plane_in none (by simp [t,point]),?_⟩
  intro y hy ne
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  have hh : (i.val:ℝ) ≠ j.val := by
    exact_mod_cast (show i.val ≠ j.val from fun e => ne (congrArg _ (Fin.ext e)))
  rw [pair,pair]
  simp [t,curve,point]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hh)]
end Param
