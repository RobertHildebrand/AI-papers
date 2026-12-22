import DCube
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

def charge (q k x : ℝ) := 6*q*k^2+3*k*x
def drift (q k x : ℝ) := x + 4*q*k
theorem separate (q x r : ℝ) (hq : 0 < q) (hx : 0 ≤ x) (hu : x < q)
    (hr : 0 ≤ r) (hb : r ≤ 1) (k l : ℕ) :
    (r+3*k) * drift q l x - charge q l x ≤
       r*x + (4*q*k*r+6*q*(k:ℝ)^2) ∧
    (k ≠ l → (r+3*k) * drift q l x - charge q l x <
       r*x + (4*q*k*r+6*q*(k:ℝ)^2)) := by
  have hs (ne : k ≠ l) : (r+3*k) * drift q l x - charge q l x <
      r*x + (4*q*k*r+6*q*(k:ℝ)^2) := by
    have hh : 0 ≤ q*r := mul_nonneg hq.le hr
    have hq' := mul_le_mul_of_nonneg_left hb hq.le
    unfold drift charge
    rcases lt_or_gt_of_ne ne with h|h
    · have hl : (k:ℝ)+1 ≤ l := by exact_mod_cast (show k+1 ≤ l by omega)
      have ha : 0 < 6*q*((l:ℝ)-k)+3*x-4*q*r := by nlinarith
      linarith only [mul_pos (show 0 < (l:ℝ)-k by linarith) ha]
    · have hl : (l:ℝ)+1 ≤ k := by exact_mod_cast (show l+1 ≤ k by omega)
      have ha : 0 < 6*q*((k:ℝ)-l)-3*x+4*q*r := by nlinarith
      linarith only [mul_pos (show 0 < (k:ℝ)-l by linarith) ha]
  refine ⟨?_,hs⟩
  by_cases h : k = l
  · subst l; unfold drift charge; exact le_of_eq (by ring)
  exact (hs h).le

variable {J : Type} [Fintype J] [DecidableEq J]
def bump (q : J → ℕ) (j : J) := 9 * Fintype.card J * q j
def factor (J : Type) [Fintype J] := 9 * Fintype.card J + 4
def tiled (q : J → ℕ) (j : J) {l : J → ℕ} (k : Pts l) (x : J → ℝ) :=
  (fun i => drift (q i) (k i).val (x i)) +
  Pi.single j ((bump q j:ℝ) - ∑ i, charge (q i) (k i).val (x i))
def normalK (r : J → ℝ) {l : J → ℕ} (k : Pts l) :=
  fun i => r i + 3*((k i).val:ℝ)

omit [Fintype J] [DecidableEq J] in
theorem zero_at {l : J → ℕ} {j : J} (hj : l j = 1) (k : Pts l) : (k j).val = 0 := by
  have := (k j).isLt
  omega

theorem tile_eval (q : J → ℕ) (j : J) {l : J → ℕ} (k u : Pts l)
    (r y : J → ℝ) (hj : l j = 1) (hr : r j = 1) :
    form (normalK r k) (tiled q j u y) = (bump q j:ℝ) +
    ∑ i, ((r i+3*(k i).val)*drift (q i) (u i).val (y i) -
      charge (q i) (u i).val (y i)) := by
  unfold tiled
  rw [map_add]
  have he (b : ℝ) : form (normalK r k) (Pi.single j b) = b := by
    change ∑ i, normalK r k i * (Pi.single j b : J → ℝ) i = b
    rw [sum_eq_single j]
    · simp [normalK,hr,zero_at hj k]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  rw [he,sum_sub_distrib]
  change (∑ i, (r i+3*(k i).val)*drift (q i) (u i).val (y i)) + _ = _
  ring

theorem tile_win (q : J → ℕ) (j : J) {l : J → ℕ} (k u : Pts l)
    (r x y : J → ℝ) (hj : l j = 1) (hr : r ∈ cube j)
    (hy : y ∈ rect q) (lt : x ≠ y → form r y < form r x) (ne : x ≠ y ∨ k ≠ u) :
    form (normalK r k) (tiled q j u y) < form (normalK r k) (tiled q j k x) := by
  rw [tile_eval _ _ _ _ _ _ hj hr.1,tile_eval _ _ _ _ _ _ hj hr.1]
  apply add_lt_add_right
  let f := fun i => 4*(q i:ℝ)*(k i).val*r i+6*(q i:ℝ)*((k i).val:ℝ)^2
  have aux (i : J) : 0 ≤ y i ∧ y i < q i := by
    obtain ⟨v,hv,rfl⟩ := (mem_rect _).mp hy
    exact ⟨by unfold emb; positivity,by unfold emb;exact_mod_cast hv i⟩
  have hs (i : J) := separate (q i) (y i) (r i) ((aux i).1.trans_lt (aux i).2)
    (aux i).1 (aux i).2 (hr.2 i).1 (hr.2 i).2 (k i).val (u i).val
  have eq (i : J) : (r i+3*(k i).val)*drift (q i) (k i).val (x i) -
      charge (q i) (k i).val (x i) = r i*x i + f i := by unfold drift charge f;ring
  simp_rw [eq]
  by_cases h : x = y
  · subst y
    apply sum_lt_sum (fun i _ => (hs i).1)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (ne.resolve_left (not_not.mpr rfl))
    exact ⟨i,mem_univ _,(hs i).2 (fun e => hi (Fin.ext e))⟩
  apply lt_of_le_of_lt (sum_le_sum (s:=univ) (fun i _ => (hs i).1))
  change (∑ i, (r i*y i+f i)) < ∑ i, (r i*x i+f i)
  have e (v : J → ℝ) : (∑ i, (r i*v i+f i)) = form r v + ∑ i, f i :=
    sum_add_distrib
  rw [e y,e x]
  exact add_lt_add_left (lt h) _
end Sector
