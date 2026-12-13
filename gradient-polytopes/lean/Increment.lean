import Pieces
open Filter Topology Set
namespace Slope
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem increment (D : V → ℝ) (C : ℝ) (bound : ∀ x, |D x| ≤ C)
    (zero : D 0 = 0) (step : ∀ᶠ y in 𝓝 0, ∀ x, D (x+y) = D x + D y) :
    ∀ x, D x = 0 := by
  have inv : ∀ᶠ y in 𝓝 (0:V), ∀ x, D (x+y) = D x := by
    filter_upwards [step] with y h
    have mult (n : ℕ) : D (n • y) = n * D y := by
      induction n with
      | zero => simp [zero]
      | succ n ih => rw [succ_nsmul,h,ih,Nat.cast_succ,add_mul,one_mul]
    have z : D y = 0 := by
      by_contra ne
      obtain ⟨n,hn⟩ := exists_nat_gt (C / |D y|)
      have b := bound (n • y)
      rw [mult,abs_mul,abs_of_nonneg (Nat.cast_nonneg n)] at b
      exact (not_lt_of_ge b) ((div_lt_iff₀ (abs_pos.mpr ne)).mp hn)
    intro x; rw [h,z,add_zero]
  have lc (x : V) (_ : x ∈ (univ : Set V)) : ∀ᶠ y in 𝓝 x, D x = D y := by
    have t : Tendsto (fun y => y-x) (𝓝 x) (𝓝 0) := by
      simpa [Pi.sub_def] using (continuous_id.sub (continuous_const (y := x))).tendsto x
    filter_upwards [t.eventually inv] with y h
    simpa using (h x).symm
  intro x
  exact (locally isPreconnected_univ D lc (mem_univ x) (mem_univ 0)).trans zero
end Slope
