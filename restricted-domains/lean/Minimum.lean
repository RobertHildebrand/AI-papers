import Sharpness
open Finset
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
theorem min_roof (L : I → ℕ) :
    IsLeast {H | ∃ z, Roof L H z} (∑ i, tri (L i/2)) := by
  exact ⟨roof_exists L _ le_rfl,fun _ ⟨_,h⟩ => roof_required h⟩

theorem least_offset (K : ℕ) (hk : 0 < K) (m : I → ℕ) (hp : ∀ i, 0 < m i) :
    IsLeast {b | attainable K (fun j : Option I => Option.elim j b m) none
      (∏ i, (K*m i+1))} (((∑ i, tri (K*m i/2))+K-1)/K) := by
  let D := ∑ i, tri (K*m i/2)
  have e (b : ℕ) : attainable K (fun j : Option I => Option.elim j b m) none
      (∏ i, (K*m i+1)) ↔ (D+K-1)/K ≤ b := by
    have t := exact_threshold K hk (fun j : Option I => Option.elim j b m) hp
    change _ ↔ D ≤ K*b at t
    refine t.trans ?_
    rw [← Nat.lt_succ_iff,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hk,Nat.succ_mul,Nat.mul_comm b]
    omega
  exact ⟨(e _).mpr le_rfl,fun b h => (e b).mp h⟩
end Grid
