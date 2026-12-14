import Height
import SharpRow

/-! Sharpness at three magnitudes. The two sides are three copies of 2
and two copies of 3. The sharpness theorem for larger rows is
`SharpRow.sharp_witness`. -/
namespace SharpRow
open Height
theorem three_example :
    primitive (![1,2,-3] : Fin 3 → ℤ) (![0,3,2] : Fin 3 → ℕ) ∧
    norm (![0,3,2] : Fin 3 → ℕ) = 5 ∧
    circuitBound (![1,2,-3] : Fin 3 → ℤ) 5 := by
  refine ⟨⟨by unfold legal; decide, by decide, ?_⟩, by decide, by unfold circuitBound; decide⟩
  intro y h hy
  have h₀ := hy 0
  have h₁ := hy 1
  have h₂ := hy 2
  simp at h₀ h₁ h₂
  simp [legal, Fin.sum_univ_succ] at h
  rcases (show (y 1=0 ∧ y 2=0) ∨ (y 1=3 ∧ y 2=2) by omega) with H | H
  · left; funext i; fin_cases i <;> simp_all
  · right; funext i; fin_cases i <;> simp_all

/-- The gcd-reduced pair is balanced and has only trivial subidentities.
It can be extended by zero to any longer row. -/
theorem pair_primitive (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let d := a.gcd b
    a*(b/d)=b*(a/d) ∧ ∀ x y, x ≤ b/d → y ≤ a/d → a*x=b*y →
      (x=0 ∧ y=0) ∨ (x=b/d ∧ y=a/d) := by
  dsimp only
  let d := a.gcd b
  have hd : 0<d := Nat.gcd_pos_of_pos_left b ha
  have A : a/d*d=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have B : b/d*d=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have rel : a*(b/d)=b*(a/d) := by
    calc a*(b/d) = (a/d*d)*(b/d) := congrArg (·*(b/d)) A.symm
         _ = (b/d*d)*(a/d) := by ring
         _ = b*(a/d) := congrArg (·*(a/d)) B
  refine ⟨rel, ?_⟩
  intro x y hx _ eqn
  have red : a/d*x=b/d*y := Nat.eq_of_mul_eq_mul_right hd (by
    calc a/d*x*d = (a/d*d)*x := by ring
         _ = (b/d*d)*y := by rw [A,B,eqn]
         _ = b/d*y*d := by ring)
  have dvd : b/d ∣ x := (Nat.coprime_div_gcd_div_gcd hd).symm.dvd_of_dvd_mul_left
    (show b/d ∣ a/d*x from ⟨y,red⟩)
  by_cases z : x=0
  · subst x; simp_all; omega
  · have X : x=b/d := Nat.le_antisymm hx (Nat.le_of_dvd (Nat.pos_of_ne_zero z) dvd)
    refine Or.inr ⟨X,Nat.eq_of_mul_eq_mul_left hb ?_⟩
    simpa only [X,rel] using eqn.symm

/-- Maximum over all unequal magnitudes, including pairs on the same side. -/
def maxCircuit (A : Finset ℕ) : ℕ :=
  A.sup fun a => A.sup fun b => if a=b then 0 else circuit a b

def witnessLength (S : Finset ℕ) := copies S + 1 + ∑ p ∈ S, (p-1)

/-- The sharpness inequality with the actual maximum circuit length and
the full length of the primitive identity on the constructed row. -/
theorem sharp_ratio (k n : ℕ) (hk : 2 ≤ k) (hn : 0<n) :
    ∃ S : Finset ℕ, primeSet S ∧ S.card=k ∧ (row S).card=k+2 ∧
      balanced S 1 (fun p => p-1) (copies S) ∧
      (∀ e x h, e ≤ 1 → (∀ p ∈ S, x p < p) → balanced S e x h →
        (e=0 ∧ (∀ p ∈ S, x p=0) ∧ h=0) ∨
        (e=1 ∧ (∀ p ∈ S, x p=p-1) ∧ h=copies S)) ∧
      n*k*maxCircuit (row S) ≤ n*witnessLength S + maxCircuit (row S) := by
  obtain ⟨S,hp,hs,hr,hb,hu,hc,_,h⟩ := sharp_witness k n hk hn
  refine ⟨S,hp,hs,hr,hb,hu,?_⟩
  have H : maxCircuit (row S) ≤ bound S := by
    apply Finset.sup_le; intro a ha
    apply Finset.sup_le; intro b hb
    split <;> first | exact Nat.zero_le _ | exact hc _ ha _ hb (by assumption)
  have pos := Nat.mul_pos hn (show 0<k by omega)
  have E : n*k-1+1=n*k := by omega
  have I := Nat.mul_le_mul_left (n*k-1) H
  have J : copies S ≤ witnessLength S := by unfold witnessLength; omega
  have K := Nat.mul_le_mul_left n J
  rw [← E, Nat.add_mul, one_mul] at h ⊢
  omega

#print axioms sharp_ratio
#print axioms pair_primitive
#print axioms three_example
end SharpRow
