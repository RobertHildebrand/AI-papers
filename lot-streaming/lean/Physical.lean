import Temporal
import Sources
namespace Reduction
open Finset Temporal
variable {X : Type} [Fintype X] [DecidableEq X] {I : Type} [Fintype I]
noncomputable def release (r : I → ℕ) (s : I → ℝ) (t : ℕ) (i : I) :=
  ∑ j ∈ univ.filter (fun j => r j ≤ r i), (s j + t)

theorem releaseEq (r : I → ℕ) (s : I → ℝ) (t : ℕ)
    (inj : Function.Injective r) (bd : ∀ i, r i < Fintype.card I) (i : I) :
    release r s t i = (↑((r i+1)*(t+1)) : ℝ) +
      ∑ j, if r j ≤ r i then s j - 1 else 0 := by
  classical
  let q : I → Fin (Fintype.card I) := fun j => ⟨r j,bd j⟩
  have bij : Function.Bijective q :=
    (Fintype.bijective_iff_injective_and_card q).mpr
      ⟨fun _ _ e => inj (congrArg Fin.val e),by simp⟩
  let S := univ.filter (fun j => r j ≤ r i)
  have e : S.image r = range (r i+1) := by
    ext k
    constructor
    · intro hk
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
    · intro hk
      have h := mem_range.mp hk
      obtain ⟨j,hj⟩ := bij.2 ⟨k,by have := bd i; omega⟩
      have he : r j = k := congrArg Fin.val hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by omega⟩,he⟩
  have card : S.card = r i+1 := by rw [← card_image_of_injective S inj,e,card_range]
  unfold S at card
  unfold release
  rw [← sum_filter,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card]
  push_cast; simp only [nsmul_eq_mul]; push_cast; linarith

def Physical (allowed : ℝ → Prop) (p : X → ℕ) (m t H : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (job : I → X) (size : I → ℝ)
    (pos : I → ℕ) (machine : I → Fin m),
    Function.Surjective job ∧ Function.Injective pos ∧
    (∀ i, pos i < Fintype.card I) ∧ (∀ i, 0 < size i ∧ allowed (size i)) ∧
    (∀ x, ∑ i with job i = x, size i = 1) ∧
    Fintype.card X + Fintype.card I * t ≤ H ∧
    Schedule (release pos size t) (fun i => size i*p (job i)) machine H

theorem iffPhysical (A : ℝ → Prop) (p : X → ℕ) (m t H : ℕ) (hp : ∀ i, 0 < p i) :
    Physical A p m t H ↔ Split A p m t H := by
  have aux {K : Type} [Fintype K] (job : K → X) (size : K → ℝ)
      (pos : K → ℕ) (machine : K → Fin m)
      (inj : Function.Injective pos) (bd : ∀ i, pos i < Fintype.card K)
      (hw : ∀ i, 0 < size i ∧ A (size i)) :=
    suffix (release pos size t) (fun i => size i*p (job i)) machine pos H
      (fun i => mul_pos (hw i).1 (Nat.cast_pos.mpr (hp _))) inj
      (fun i j le => sum_le_sum_of_subset_of_nonneg
        (fun k hk => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hk).2 le⟩)
        (fun k _ _ => add_nonneg (hw k).1.le (Nat.cast_nonneg _)))
  constructor <;> rintro ⟨K,f,job,size,pos,mach,sur,inj,bd,hw,vol,total,h⟩ <;>
    refine ⟨K,f,job,size,pos,mach,sur,inj,bd,hw,vol,total,?_⟩
  · intro i
    have e := (aux job size pos mach inj bd hw).mp h i
    rw [releaseEq pos size t inj bd] at e
    exact e
  · apply (aux job size pos mach inj bd hw).mpr
    intro i
    rw [releaseEq pos size t inj bd]
    exact h i

variable {m J : ℕ} {w : Fin J → ℕ} {B : ℕ}
theorem positive (hj : 0 < J) (hw : ∀ j, 0 < w j) : ∀ i, 0 < dur w B m i := by
  rintro (i|j)
  · exact lt_of_le_of_lt (Nat.zero_le _) (long w B hj i)
  · exact hw j

theorem two {A : ℝ → Prop} (one : A 1) (hj : 0 < J) (hw : ∀ j, 0 < w j)
    (total : ∑ j, w j = 2*B) :
    Physical A (dur w B 2) 2 (B+1) (C B 2 J+B) ↔ balanced w B 2 :=
  (iffPhysical _ _ _ _ _ (positive hj hw)).trans (partition w B one hj total)

theorem three {A : ℝ → Prop} (one : A 1) (hm : 0 < m) (hj : J = 3*m)
    (total : ∑ j, w j = m*B) (range : ∀ j, B < 4*w j ∧ 2*w j < B) :
    Physical A (dur w B m) m (B+1) (C B m J+B) ↔ triples w B m :=
  (iffPhysical _ _ _ _ _ (positive (by omega : 0 < J) (fun j => by have := range j; omega))).trans
    (threePartition w B one hm hj total range)
#print axioms two
#print axioms three
end Reduction
