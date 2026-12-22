import BGrid
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

def corners (q : J → ℕ) (x : Pts q) :=
  ∀ i, (x i).val = 0 ∨ (x i).val+1 = q i

theorem check_corners (K : Set (J → ℝ)) (cv : Convex ℝ K)
    (a : J → J → ℤ) (b : J → ℤ) (q : J → ℕ) :
    (∀ z ∈ gridZ a b q, vec z ∈ K) ↔
    ∀ x : Pts q, corners q x → vec (pointZ a b x) ∈ K := by
  constructor
  · exact fun h x _ => h _ (mem_image_of_mem _ (mem_univ x))
  intro h z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  have ind (s : Finset J) (u : Pts q)
      (hu : ∀ i ∉ s, (u i).val = 0 ∨ (u i).val+1 = q i) :
      vec (pointZ a b u) ∈ K := by
    induction s using Finset.induction_on generalizing u with
    | empty => exact h u (fun i => hu i (notMem_empty _))
    | @insert i s hi ih =>
      by_cases base : (u i).val = 0
      · apply ih
        intro j hj
        by_cases e : j = i
        · subst j;exact Or.inl base
        exact hu j (by simp [hj,e])
      have lt := (u i).isLt
      let l : Fin (q i) := ⟨0,by omega⟩
      let r : Fin (q i) := ⟨q i-1,by omega⟩
      let v := fun k : Fin (q i) => Function.update u i k
      have ok (k : Fin (q i)) (hk : k = l ∨ k = r) : vec (pointZ a b (v k)) ∈ K := by
        apply ih
        intro j hj
        by_cases e : j = i
        · subst j
          simp only [v,Function.update_self]
          rcases hk with rfl|rfl
          · exact Or.inl rfl
          · exact Or.inr (Nat.sub_add_cancel (by omega))
        rw [show v k j = u j from Function.update_of_ne e _ _]
        exact hu j (by simp [hj,e])
      let t := ((u i).val:ℝ)/r.val
      have pos : 0 < r.val := by change 0 < q i-1;omega
      have hle : t ≤ 1 := (div_le_one (by positivity : (0:ℝ) < r.val)).mpr
        (Nat.cast_le.mpr (show (u i).val ≤ q i - 1 by omega))
      have eq : t*(r.val:ℝ) = (u i).val := div_mul_cancel₀ _ (by positivity)
      have mix := cv (ok l (.inl rfl)) (ok r (.inr rfl)) (sub_nonneg.mpr hle)
        (show 0 ≤ t by unfold t;positivity) (sub_add_cancel _ _)
      have rep (y : Pts q) : vec (pointZ a b y) = vec b + lin a (fun j => (y j).val) := by
        rw [pointZ,vadd,lin_eval]
        apply congrArg (vec b + ·)
        ext j; simp [vec,sum_apply]
      rw [rep,rep,smul_add,smul_add,add_add_add_comm,← add_smul,sub_add_cancel,one_smul,
        ← map_smul,← map_smul,← map_add] at mix
      rw [rep]
      convert mix using 3
      funext j
      by_cases e : j = i
      · subst j
        simp [v,l,eq]
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,v,Function.update_of_ne e]
      ring
  exact ind univ x (by simp)
end Body
