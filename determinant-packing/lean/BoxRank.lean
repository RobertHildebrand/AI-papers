import LayerVertex
import Corner
open Delta Dyadic Finset
noncomputable section
namespace Layers
variable {n r m : ℕ} {F : Fin r → IV n} {e : Fin r → ℕ} {s : IV n}
def lengths (s : IV n) : Vec n := fun i => level (s i)
def liftNat (a : Vec n) : IV n := fun i => a i

theorem no_collision (hp : binaryRank F e s m) (bound : ∀ i, s i < (2:ℤ)^m)
    {a b : Vec n} (ha : a ∈ box (lengths s)) (hb : b ∈ box (lengths s))
    (h : same F e (liftNat b) (liftNat a)) : a = b := by
  let t := s + (liftNat a - liftNat b)
  have ht : same F e s t := by
    unfold same t
    rw [add_sub_cancel_left]
    exact h
  have recover (j : ℕ) (hj : j ≤ m) : ∀ i, s i < (2:ℤ)^j → a i = b i := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have agree (k : ℕ) (hk : k < j) (i : Fin n) (hi : s i < (2:ℤ)^k) : t i = s i := by
        simp [t,liftNat,ih k hk (by omega) i hi]
      intro i hi
      have dv := lift (from_binary hp) ht j hj agree i
      simp only [t,Pi.add_apply,Pi.sub_apply,liftNat,add_sub_cancel_left] at dv
      have upper (v : Vec n) (hv : v ∈ box (lengths s)) : (v i : ℤ) < (2:ℤ)^j := by
        have h' := (Dyadic.mem.mp hv i).trans_le
          (pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) (show lengths s i ≤ j from level_le hi))
        exact_mod_cast h'
      have h1 := first_increase (by positivity) (upper b hb) dv
      have h2 := first_increase (by positivity : (0:ℤ) ≤ b i) (upper a ha)
        (by simpa using dvd_neg.mpr dv : (2:ℤ)^j ∣ (b i : ℤ)-a i)
      omega
  exact funext fun i => recover m le_rfl i (bound i)

theorem occupancy {G : Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (φ : Vec n →+ G) (hp : binaryRank F e s m) (bound : ∀ i, s i < (2:ℤ)^m)
    (compat : ∀ a b, φ a = φ b → same F e (liftNat b) (liftNat a)) :
    occ φ (lengths s) = 1 := by
  refine le_antisymm (Finset.sup_le ?_) (occ_pos φ _)
  intro u _
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  exact no_collision hp bound ha hb (compat a b (ea.trans eb.symm))

#print axioms no_collision
#print axioms occupancy
end Layers
