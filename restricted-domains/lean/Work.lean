import Search
open Finset
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
def scans (p : ℕ) [Fact p.Prime] (n : I → ℕ) :=
  Fintype.card (Sample I (ZMod p) × Pts n × Pts n)
theorem scan_count (p : ℕ) [Fact p.Prime] (n : I → ℕ) :
    scans p n = p^(Fintype.card I+1) * (∏ i, n i)^2 := by
  simp [scans,Sample,Pts,Fintype.card_pi,ZMod.card,pow_succ]

theorem search_work (q n : I → ℕ) (hq : ∀ i, 0 < q i) (hn : ∀ i, n i ≤ q i)
    {H p : ℕ} [Fact p.Prime] (hh : 1 ≤ H)
    (hb : p ≤ 2 * (searchCap (Fintype.card I) * H)) :
    let d := Fintype.card I + 1
    let R := 2 * searchCap (Fintype.card I)
    let V := H * ∏ i, q i
    (R * H)^2 + scans p n ≤ (R^2 + R^d) * V ^ max d 2 := by
  intro d R V
  let Q := ∏ i, q i
  have hQ : 1 ≤ Q := Nat.succ_le_of_lt (prod_pos fun i _ => hq i)
  have hP : (∏ i, n i) ≤ Q := prod_le_prod' (fun i _ => hn i)
  have h0 : p ≤ R*H := by unfold R; rwa [mul_assoc]
  change _ ≤ _ * (H*Q)^max d 2
  rw [add_mul,mul_pow H,scan_count,mul_pow R]
  apply Nat.add_le_add
  · rw [← mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (le_max_right d 2))).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  rw [← mul_assoc]
  exact Nat.mul_le_mul
    ((Nat.pow_le_pow_left h0 d).trans (by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hh (le_max_left _ _))))
    ((Nat.pow_le_pow_left hP 2).trans (Nat.pow_le_pow_right hQ (le_max_right _ _)))

def winners {X S : Type} [Fintype X] (f : S → X → X → ℝ) (s : S) := by
  classical
  exact univ.filter (fun x => ∀ y, x ≠ y → f s x y < f s x x)

theorem best_scan {S X : Type} [Fintype S] [Nonempty S] [Fintype X]
    (f : S → X → X → ℝ) :
    ∃ s : S, ∀ t : S, ∀ G : Finset X,
    (∀ x ∈ G, ∀ y, x ≠ y → f t x y < f t x x) → G.card ≤ (winners f s).card := by
  classical
  obtain ⟨s,_,hm⟩ := exists_max_image univ (fun a => (winners f a).card) univ_nonempty
  refine ⟨s,fun t G h => (card_le_card ?_).trans (hm t (mem_univ _))⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,h x hx⟩
end Grid
