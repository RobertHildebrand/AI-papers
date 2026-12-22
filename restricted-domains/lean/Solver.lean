import Work
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
def boxC (I : Type) [Fintype I] := 8*((Fintype.card I:ℝ)+1)
def cols (q : I → ℕ) (C : ℝ) := fun i => spanCount (q i) C

def scanSet (q : I → ℕ) (H : ℕ) (C : ℝ) {p : ℕ} [Fact p.Prime] (s : Sample I (ZMod p)) :=
  let w := fun i => ((H:ℝ)/C)/(q i:ℝ)^2
  let u := fun x : Pts (cols q C) => fun i => (x i).val
  let z := searchZ ((H:ℝ)/2) w u s
  (univ : Finset (Pts (cols q C))).filter fun x =>
    (0 ≤ z x ∧ z x < H) ∧ ∀ y, x ≠ y →
      score (tilt s) w (emb (u x)) (emb (u y)) (z y) <
      score (tilt s) w (emb (u x)) (emb (u x)) (z x)

set_option maxHeartbeats 1000000
theorem solve_search (q : I → ℕ) {H : ℕ} (hH : 8 ≤ H)
    (hq : ∀ i, 0 < q i) (hm : ∀ i, q i ≤ H)
    (p : ℕ) [Fact p.Prime] (lo : searchCap (Fintype.card I)*H < p)
    (hi : p ≤ 2 * (searchCap (Fintype.card I)*H)) :
    let d := Fintype.card I+1
    let R := 2 * searchCap (Fintype.card I)
    let V := H * ∏ i, q i
    let C := boxC I
    (R*H)^2 + scans p (cols q C) ≤ (R^2 + R^d)*V^max d 2 ∧
    ∃ s : Sample I (ZMod p), (∀ t : Sample I (ZMod p),
      (scanSet q H C t).card ≤ (scanSet q H C s).card) ∧
      ∃ r, (∀ t, cost q H r ≤ cost q H t) ∧
        cost q H r ≤ constD (Fintype.card I) * (scanSet q H C s).card := by
  intro d R V C
  obtain ⟨r,_,hr⟩ := exists_max_image univ (scale q H) univ_nonempty
  have ht (t : Finset I) : 0 < scale q H t := by
    have hp : 0 < ∏ i ∈ t, (q i:ℝ) := prod_pos fun i _ => by exact_mod_cast hq i
    have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
    exact Real.rpow_pos_of_pos (mul_pos hh hp) _
  have all (t : Finset I) : (H:ℝ) * (∏ i ∈ t, (q i:ℝ)) ≤ scale q H r ^ (t.card+2) := by
    rw [← scale_pow]
    exact pow_le_pow_left₀ (ht t).le (hr t (mem_univ _)) _
  have ub := (scale_bounds (by omega : 1 ≤ H) q hm r (fun t => hr t (mem_univ _))).2
  obtain ⟨n,z,G,a,w,hn,he,hw,⟨s,hz,ha⟩,hb,hc,hs⟩ :=
    bounded_search q hH hq hm _ (ht r) all ⟨r,(scale_pow q H r).symm⟩ ub p lo C rfl
  subst n w z a
  obtain ⟨b,_,hbest⟩ := exists_max_image univ
    (fun u : Sample I (ZMod p) => (scanSet q H C u).card) univ_nonempty
  refine ⟨search_work q _ hq hn (by omega : 1 ≤ H) hi,b,
    fun t => hbest t (mem_univ _),r,?_,?_⟩
  · intro t
    exact div_le_div_of_nonneg_left (by unfold volume; positivity)
      (pow_pos (ht t) _) (pow_le_pow_left₀ (ht t).le (hr t (mem_univ _)) _)
  have sg : G ⊆ scanSet q H C s := fun x hx => mem_filter.mpr ⟨mem_univ _,hb x,hs x hx⟩
  exact hc.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr ((card_le_card sg).trans (hbest s (mem_univ _))))
    (by unfold C boxC; positivity))
end Grid
