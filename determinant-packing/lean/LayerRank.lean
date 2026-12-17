import Base
open Delta Matrix
namespace Layers
variable {n r m : ℕ} {F : Fin r → IV n} {e : Fin r → ℕ} {s t : IV n}

/-- Rows have moduli 2^(e k). The two slack vectors have the same syndrome. -/
def same (F : Fin r → IV n) (e : Fin r → ℕ) (s t : IV n) :=
  ∀ k, (2:ℤ)^(e k) ∣ F k ⬝ᵥ (t-s)

/-- Trivial binary kernel on the columns with s i ≥ 2^j, using rows e k > j.
Vectors in the binary kernel are represented by arbitrary integral lifts. -/
def passes (F : Fin r → IV n) (e : Fin r → ℕ) (s : IV n) (m : ℕ) :=
  ∀ j < m, ∀ u : IV n, (∀ i, s i < (2:ℤ)^j → u i = 0) →
    (∀ k, j < e k → (2:ℤ) ∣ F k ⬝ᵥ u) → ∀ i, (2:ℤ) ∣ u i

theorem lift (hp : passes F e s m) (ht : same F e s t) (j : ℕ) (hj : j ≤ m)
    (agree : ∀ k < j, ∀ i, s i < (2:ℤ)^k → t i = s i) :
    ∀ i, (2:ℤ)^j ∣ t i - s i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have prev := ih (by omega) (fun k hk => agree k (by omega))
    choose u hu using prev
    have eq : t-s = (2:ℤ)^j • u := funext hu
    have oddtest (k : Fin r) (hk : j < e k) : (2:ℤ) ∣ F k ⬝ᵥ u := by
      have h := dvd_trans (pow_dvd_pow (2:ℤ) hk) (ht k)
      rw [eq,dotProduct_smul,smul_eq_mul,pow_succ] at h
      exact (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^j ≠ 0)).mp h
    have support (i : Fin n) (h : s i < (2:ℤ)^j) : u i = 0 := by
      have p := hu i
      rw [agree j (by omega) i h,sub_self] at p
      exact (mul_eq_zero.mp p.symm).resolve_left (by positivity)
    intro i
    rw [hu,pow_succ]
    exact mul_dvd_mul_left _ (hp j (by omega) u support oddtest i)

lemma first_increase {a b d : ℤ} (hb : 0 ≤ b) (ha : a < d) (hd : d ∣ b-a) : a ≤ b := by
  by_contra! bad
  have h := Int.le_of_dvd (by omega : 0 < a-b) (by simpa using dvd_neg.mpr hd : d ∣ a-b)
  omega
#print axioms lift
end Layers
