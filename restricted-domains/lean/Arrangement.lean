import RegionCount
import Mathlib.Combinatorics.SetFamily.Shatter
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {J L : Type} [Fintype J] [Fintype L]
def side (a : L → J → ℝ) (b : L → ℝ) (x : J → ℝ) (i : L) :=
  form (a i) x + b i

def signs (a : L → J → ℝ) (b : L → ℝ) (U : Set (J → ℝ)) :=
  (univ : Finset (Finset L)).filter fun S => ∃ x ∈ U, ∀ i,
    (i ∈ S → 0 < side a b x i) ∧ (i ∉ S → side a b x i < 0)

def active (a : L → J → ℝ) (b : L → ℝ) (U : Set (J → ℝ)) :=
  (univ : Finset (Finset L)).filter fun (S : Finset L) =>
    LinearIndependent ℝ (fun i : ↥S => a i) ∧ ∃ x ∈ U, ∀ i ∈ S, side a b x i = 0

omit [Fintype L] in
theorem sign_dot {S : Finset L} (v z : ↥S → ℝ)
    (h : ∀ i, (0 < v i → 0 < z i) ∧ (¬0 < v i → z i < 0)) (i : ↥S) :
    0 ≤ v i*z i ∧ (v i ≠ 0 → 0 < v i*z i) := by
  rcases lt_trichotomy (v i) 0 with hn|hn|hn
  · have hp := mul_pos_of_neg_of_neg hn ((h i).2 (not_lt.mpr hn.le))
    exact ⟨hp.le,fun _ => hp⟩
  · simp [hn]
  · have hp := mul_pos hn ((h i).1 hn)
    exact ⟨hp.le,fun _ => hp⟩

set_option maxHeartbeats 1000000
theorem shattered_active (a : L → J → ℝ) (b : L → ℝ) (U : Set (J → ℝ)) (hc : Convex ℝ U) :
    (signs a b U).shatterer ⊆ active a b U := by
  intro S hS
  let f := fun (x : J → ℝ) (i : ↥S) => side a b x i
  have hit (v : ↥S → ℝ) : ∃ x ∈ U, ∀ i, (0 < v i → 0 < f x i) ∧ (¬0 < v i → f x i < 0) := by
    let t := S.attach.filter (fun i => 0 < v i)
    obtain ⟨T,hT,he⟩ := mem_shatterer.mp hS
      (show t.image Subtype.val ⊆ S by
        intro j hj; obtain ⟨i,_,rfl⟩ := mem_image.mp hj; exact i.property)
    obtain ⟨x,hx,hs⟩ := (mem_filter.mp hT).2
    refine ⟨x,hx,fun i => ?_⟩
    have hi : i.val ∈ T ↔ 0 < v i := by
      have em : i.val ∈ T ↔ i.val ∈ S ∩ T := by simp [i.property]
      rw [em,he]
      constructor
      · intro hm
        obtain ⟨j,hj,he'⟩ := mem_image.mp hm
        have eq : j = i := Subtype.ext he'
        subst j
        exact (mem_filter.mp hj).2
      exact fun h => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_attach _ _,h⟩,rfl⟩
    exact ⟨fun h => (hs i).1 (hi.mpr h),fun h => (hs i).2 (mt hi.mp h)⟩
  have hz : ∃ x ∈ U, f x = 0 := by
    have ex (t : Finset ↥S) : ∃ x ∈ U, ∀ i : ↥S, (i ∈ t → 0 < f x i) ∧ (i ∉ t → f x i < 0) := by
      obtain ⟨x,hx,hs⟩ := hit (fun i => if i ∈ t then 1 else 0)
      exact ⟨x,hx,fun i => ⟨fun hi => (hs i).1 (by simp [hi]),fun hi => (hs i).2 (by simp [hi])⟩⟩
    choose x hx hs using ex
    let Y := Set.range (fun t => f (x t))
    have h0 : (0 : ↥S → ℝ) ∈ convexHull ℝ Y := by
      by_contra h
      obtain ⟨v,hv⟩ := outside (Set.finite_range _) h
      let t := univ.filter (fun i => 0 < v i)
      have e := hv (f (x t)) (Set.mem_range_self t)
      rw [map_zero] at e
      apply e.not_ge
      change 0 ≤ ∑ i, v i * f (x t) i
      exact sum_nonneg fun i _ => (sign_dot v (f (x t)) (fun j => by simpa [t] using hs t j) i).1
    have cf : Convex ℝ (f '' U) := by
      rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ α β hα hβ he
      refine ⟨_,hc hy hz hα hβ he,?_⟩
      ext i
      simp [f,side]
      linear_combination -b i * he
    apply (convexHull_min (s:=Y) _ cf) h0
    rintro _ ⟨t,rfl⟩
    exact ⟨x t,hx t,rfl⟩
  obtain ⟨x,hx,hz⟩ := hz
  refine mem_filter.mpr ⟨mem_univ _,?_,x,hx,fun i hi => congrFun hz ⟨i,hi⟩⟩
  apply Fintype.linearIndependent_iff.mpr
  intro v hv i
  by_contra hi
  obtain ⟨y,_,hy⟩ := hit v
  have pos : 0 < ∑ j, v j * f y j := sum_pos'
    (fun j _ => (sign_dot v (f y) hy j).1) ⟨i,mem_univ _,(sign_dot v (f y) hy i).2 hi⟩
  apply pos.ne'
  calc
    _ = ∑ j : ↥S, v j * form (a j) (y-x) := by
      apply sum_congr rfl
      intro j _
      have e : form (a j) x + b j = 0 := congrFun hz j
      unfold f side
      rw [map_sub]
      congr 1; linarith
    _ = form (∑ j : ↥S, v j • a j) (y-x) := by
      simp only [form,LinearMap.coe_mk,AddHom.coe_mk,sum_apply,Pi.smul_apply,smul_eq_mul,
        sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]
    _ = 0 := by rw [hv]; simp [form]

theorem sign_bound (a : L → J → ℝ) (b : L → ℝ) (U : Set (J → ℝ)) (hc : Convex ℝ U) :
    (signs a b U).card ≤ (active a b U).card :=
  (card_le_card_shatterer _).trans (card_le_card (shattered_active a b U hc))
end Grid
