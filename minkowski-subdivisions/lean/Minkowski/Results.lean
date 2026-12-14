import Minkowski.GridBound
import Minkowski.Upper
import Minkowski.ArrayTU
import Minkowski.Integral

namespace Minkowski
theorem array_integral {α β : Type*} [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] :
    ∀ x, Integral.ActiveVertex (arrayExtension α β) x → ∀ j, Integral.Whole (x j) :=
  (Integral.integral_iff_tu _).mpr arrayExtension_tu

theorem BraidVertex.swap {ι : Type*} {x y : Vec ι} (v : BraidVertex x y) :
    BraidVertex y x := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨⟨braid_self _,braid_self _,braid_self _⟩,?_⟩
  rintro ⟨u,w⟩ ⟨hu,hw,h⟩
  have e : (w,u) ∈ Ext (BraidFace x) (BraidFace y) (BraidFace (x+y)) :=
    ⟨hw,hu,by change u+w ∈ BraidFace (y+x) at h; rwa [add_comm u,add_comm y] at h⟩
  rw [v] at e
  exact congrArg Prod.swap (Set.mem_singleton_iff.mp e)

namespace Chains
theorem powers (m : ℕ) : ∃ D, Chain m D ∧ 2^m ∈ D := by
  induction m with
  | zero => exact ⟨_,.start,by simp⟩
  | succ m ih =>
    obtain ⟨D,h,hd⟩ := ih
    exact ⟨_,h.step hd hd,by simp [pow_succ,mul_two]⟩

theorem dyadic {m k : ℕ} (dim : max 1 (3*m) ≤ k) :
    ∃ (x y : Vec (Fin k)) (i : Fin k), BraidVertex x y ∧ x i = 1/(2:ℝ)^m := by
  obtain ⟨D,h,hd⟩ := powers m
  simpa using h.vertex hd (by positivity) dim

def Both (k Q : ℕ) := ∀ x y : Vec (Fin k), BraidVertex x y → ∀ i,
  (∃ n : ℤ, (Q:ℝ)*x i = n) ∧ (∃ n : ℤ, (Q:ℝ)*y i = n)

theorem least_grid (k : ℕ) :
    ∃ Q : ℕ, 0 < Q ∧ Both k Q ∧ (∀ R, 0 < R → Both k R → Q ≤ R) ∧
      Q ≤ (4^k * 4^k).factorial ∧
      ∀ m : ℕ, 6*m ≤ k → 0 < k → 2^(2^m) ≤ (2^m+1)*Q := by
  classical
  have c := Rounding.factorial_grid k
  have b : Both k (4^k * 4^k).factorial :=
    fun x y v i => ⟨c x y v i,c y x v.swap i⟩
  have ex : ∃ Q, 0 < Q ∧ Both k Q := ⟨_,Nat.factorial_pos _,b⟩
  obtain ⟨p,g⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex,p,g,fun _ a d => Nat.find_min' ex ⟨a,d⟩,
    Nat.find_min' ex ⟨Nat.factorial_pos _,b⟩,
    fun _ => double_exponential (fun x y v i => (g x y v i).1) p⟩
end Chains
end Minkowski
