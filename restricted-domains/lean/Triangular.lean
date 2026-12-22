import ProfileBounds
open Finset
noncomputable section
namespace Grid
def tri (n : ℕ) := n*(n+1)/2
theorem tri_two (n : ℕ) : 2*tri n = n*(n+1) := by
  unfold tri
  have h : 2 ∣ n*(n+1) := by
    rcases Nat.even_or_odd n with h|h
    · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp h.add_one) _
  exact Nat.mul_div_cancel' h
theorem tri_succ (n : ℕ) : tri (n+1) = tri n + (n+1) := by
  nlinarith [tri_two n,tri_two (n+1)]
theorem tri_mono {i j : ℕ} (h : i ≤ j) : tri i ≤ tri j :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))
def pen (k x : ℕ) := tri ((x-k)+(k-1-x))
theorem pen_bound {k x L r : ℕ} (h : x ≤ L) (hk : k ≤ r+1) (hr : L ≤ k+r) :
    pen k x ≤ tri r := by unfold pen; apply tri_mono; omega
theorem pen_eq (k x : ℕ) :
    2*(pen k x:ℝ) = ((x:ℝ)-k)*(x-k+1) := by
  have h := tri_two (x-k+(k-1-x))
  have e : 2*(pen k x:ℝ) = (((x-k+(k-1-x):ℕ):ℝ):ℝ)*(((x-k+(k-1-x):ℕ):ℝ)+1:ℝ) := by
    unfold pen; exact_mod_cast h
  rw [e]
  rcases le_or_gt k x with h1|h1
  · rw [show x-k+(k-1-x) = x-k by omega,Nat.cast_sub h1]
  rw [show x-k+(k-1-x) = k-(x+1) by omega,Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
  ring

theorem tangent_pen (k x y : ℕ) :
    ((x:ℝ)+1/2-k) * (x-y) - ((pen k x:ℝ)-pen k y) = ((x:ℝ)-y)^2/2 := by
  linear_combination -(1/2) * pen_eq k x + (1/2) * pen_eq k y

def curved (z : ℕ → ℕ) (L : ℕ) :=
  ∀ i, i+2 ≤ L → z i + z (i+2) + 1 ≤ 2*z (i+1)

theorem rise {z : ℕ → ℕ} {L : ℕ} (hc : curved z L) (n k : ℕ) (hn : n+1 ≤ L)
    (hs : z n + k + 1 ≤ z (n+1)) :
    z 0 + (n+1)*k + tri (n+1) ≤ z (n+1) := by
  induction n generalizing k with
  | zero => simpa [tri] using hs
  | succ n ih =>
    have h := hc n hn
    change z n + z (n+1+1) + 1 ≤ 2*z (n+1) at h
    have g := ih (k+1) (by omega) (by omega)
    rw [tri_succ (n+1)]
    nlinarith

theorem center_drop (z : ℕ → ℕ) (L M : ℕ) (hc : curved z L)
    (h : ∀ i, i ≤ L → M ≤ z i) :
    M + tri (L/2) ≤ z (L/2) := by
  generalize ha : L/2 = a
  cases a with
  | zero => simpa [tri] using h 0 (by omega)
  | succ n =>
    by_cases g : z n < z (n+1)
    · have hh := rise hc n 0 (by omega) (by omega)
      have h0 := h 0 (by omega)
      omega
    let w := fun i => z (2*(n+1)-i)
    have hw : curved w (2*(n+1)) := by
      intro i hi
      have e := hc (2*(n+1)-(i+2)) (by omega)
      rw [show 2*(n+1)-(i+2)+2 = 2*(n+1)-i by omega,
        show 2*(n+1)-(i+2)+1 = 2*(n+1)-(i+1) by omega] at e
      unfold w; omega
    have hz : w n + 0 + 1 ≤ w (n+1) := by
      unfold w
      rw [show 2*(n+1)-n = n+2 by omega, show 2*(n+1)-(n+1) = n+1 by omega]
      have e := hc n (by omega)
      omega
    have hh := rise hw n 0 (by omega) hz
    unfold w at hh
    rw [Nat.sub_zero,show 2*(n+1)-(n+1) = n+1 by omega] at hh
    have h0 := h (2*(n+1)) (by omega)
    omega
end Grid
