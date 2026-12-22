import Triangular
open Finset
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]

def Inside (L x : I → ℕ) := ∀ i, x i ≤ L i
def Roof (L : I → ℕ) (H : ℕ) (z : (I → ℕ) → ℕ) :=
  ∀ x, Inside L x → z x ≤ H ∧ ∃ t : I → ℝ, ∀ y, Inside L y → x ≠ y →
    (z y:ℝ) + value t y < z x + value t x

omit [Fintype I] in
theorem inside_update {L x : I → ℕ} (hx : Inside L x) (i : I) {j} (hj : j ≤ L i) :
    Inside L (Function.update x i j) := by
  intro k
  by_cases h : k = i
  · subst k; simpa using hj
  rw [Function.update_of_ne h]
  exact hx k

theorem roof_required {L : I → ℕ} {H z} (h : Roof L H z) :
    ∑ i, tri (L i/2) ≤ H := by
  have ind (S : Finset I) (x) (hx : Inside L x) (he : ∀ j ∈ S, x j = L j/2) :
      ∑ j ∈ S, tri (L j/2) ≤ z x := by
    induction S using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i S hi ih =>
      let u := fun n => Function.update x i n
      let w := fun n => z (u n)
      have e : u (L i/2) = x := by
        unfold u; rw [← he i (mem_insert_self _ _),Function.update_eq_self]
      have hu (n) (hn : n ≤ L i) : Inside L (u n) := inside_update hx i hn
      have hb (n) (hn : n ≤ L i) : ∑ j ∈ S, tri (L j/2) ≤ w n := by
        apply ih _ (hu n hn)
        intro j hj
        have ne : j ≠ i := fun h' => hi (h' ▸ hj)
        exact (Function.update_of_ne ne _ _).trans (he j (mem_insert_of_mem hj))
      have hc : curved w (L i) := by
        intro n hn
        obtain ⟨t,ht⟩ := (h _ (hu (n+1) (by omega))).2
        have eq (k) : value t (u k) = t i*k + ∑ j ∈ univ.erase i, t j * x j := by
          rw [value,← add_sum_erase _ _ (mem_univ i)]
          unfold u
          rw [Function.update_self]
          congr 1
          apply sum_congr rfl
          intro j hj
          rw [Function.update_of_ne (mem_erase.mp hj).1]
        have ne (a b) (hab : a ≠ b) : u a ≠ u b := by
          intro bad; exact hab (by simpa [u] using congrFun bad i)
        have a := ht _ (hu n (by omega)) (ne _ _ (by omega))
        have b := ht _ (hu (n+2) hn) (ne _ _ (by omega))
        rw [eq,eq] at a b
        push_cast at a b
        have e' : (z (u n):ℝ) + z (u (n+2)) < 2*z (u (n+1)) := by linarith
        exact_mod_cast (show z (u n) + z (u (n+2)) < 2*z (u (n+1)) by exact_mod_cast e')
      rw [sum_insert hi,add_comm]
      have g := center_drop w (L i) _ hc hb
      unfold w at g
      rwa [e] at g
  let x := fun i => L i/2
  have hx : Inside L x := fun i => Nat.div_le_self _ _
  exact (ind univ x hx (fun _ _ => rfl)).trans (h x hx).1

omit [DecidableEq I] in
theorem roof_exists (L : I → ℕ) (H : ℕ) (h : ∑ i, tri (L i/2) ≤ H) :
    ∃ z, Roof L H z := by
  let k := fun i => L i/2+1
  let f := fun x : I → ℕ => ∑ i, pen (k i) (x i)
  let z := fun x => H - f x
  have he (x) (hx : Inside L x) : (z x:ℝ) = H - (f x:ℝ) := by
    apply Nat.cast_sub
    exact le_trans (sum_le_sum fun i _ => pen_bound (hx i) (le_refl _) (by unfold k; omega)) h
  refine ⟨z,fun x hx => ⟨Nat.sub_le _ _,fun i => (x i:ℝ)+1/2-k i,?_⟩⟩
  intro y hy ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have diff (j) : ((x j:ℝ)+1/2-k j)*(y j:ℝ) - (pen (k j) (y j):ℝ) ≤
      ((x j:ℝ)+1/2-k j)*(x j:ℝ) - (pen (k j) (x j):ℝ) := by
    linarith [tangent_pen (k j) (x j) (y j),sq_nonneg ((x j:ℝ)-y j)]
  have strict : ((x i:ℝ)+1/2-k i)*(y i:ℝ) - (pen (k i) (y i):ℝ) <
      ((x i:ℝ)+1/2-k i)*(x i:ℝ) - (pen (k i) (x i):ℝ) := by
    have nh : (x i:ℝ) ≠ (y i:ℝ) := by exact_mod_cast hi
    linarith [tangent_pen (k i) (x i) (y i),sq_pos_of_ne_zero (sub_ne_zero.mpr nh)]
  have v := sum_lt_sum (fun j (_ : j ∈ univ) => diff j) ⟨i,mem_univ _,strict⟩
  rw [sum_sub_distrib,sum_sub_distrib] at v
  rw [he _ hy,he _ hx]
  unfold f value
  rw [Nat.cast_sum,Nat.cast_sum]
  linarith
end Grid
