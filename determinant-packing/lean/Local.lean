import Base
noncomputable section
open Matrix Set MeasureTheory
namespace Delta
variable {n m : ℕ}
def feasible (A : Fin m → IV n) (b : IV m) (x : IV n) := ∀ i, A i ⬝ᵥ x ≤ b i
def irred (A : Fin m → IV n) (b : IV m) (x : IV n) :=
  feasible A b x ∧ ∀ u, feasible A b (x+u) → feasible A b (x-u) → u = 0
def realRows (A : Fin m → IV n) : Fin m → V n := fun i => castV (A i)
def slack (A : Fin m → IV n) (b : IV m) (x : IV n) (i : Fin m) : ℝ :=
  ↑(b i - A i ⬝ᵥ x)
def nr (A : Fin m → IV n) (b : IV m) (x : IV n) (i : Fin m) : V n :=
  (1+slack A b x i)⁻¹ • realRows A i
variable {A : Fin m → IV n} {b : IV m} {x y : IV n}

lemma castdot (a u : IV n) : castV a ⬝ᵥ castV u = (↑(a ⬝ᵥ u) : ℝ) := by
  simp [dotProduct,castV]
lemma castsub (x y : IV n) : castV (x-y) = castV x - castV y := by
  ext; simp [castV]
lemma sn (hx : feasible A b x) (i) : 0 ≤ slack A b x i :=
  by unfold slack; exact_mod_cast sub_nonneg.mpr (hx i)

lemma localBest {g : Fin n → Fin m} (hg : Best (realRows A) (rows (realRows A) g))
    (hx : feasible A b x) : ∃ f, Best (nr A b x) (rows (nr A b x) f) := by
  apply getBest g
  rw [show rows (nr A b x) g =
    Matrix.of (fun i j => (1+slack A b x (g i))⁻¹ * rows (realRows A) g i j) by rfl,
    det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    inv_ne_zero (by have := sn hx (g i); linarith)) hg.1

lemma isolated {f : Fin n → Fin m} (hx : irred A b x) (hf : Best (nr A b x) (rows (nr A b x) f))
    (u : IV n) (hu : oneNorm (rows (nr A b x) f *ᵥ castV u) < 1) : u = 0 := by
  have step (i : Fin m) : |A i ⬝ᵥ u| ≤ b i - A i ⬝ᵥ x := by
    have h := (normRow hf i (castV u)).trans_lt hu
    rw [nr,smul_dotProduct,smul_eq_mul,realRows,castdot,abs_mul,abs_inv,
      abs_of_pos (show 0 < 1 + slack A b x i by have := sn hx.1 i; linarith),
      inv_mul_lt_iff₀ (by have := sn hx.1 i; linarith),mul_one] at h
    unfold slack at h
    have hh : |A i ⬝ᵥ u| < 1 + (b i - A i ⬝ᵥ x) := by exact_mod_cast h
    omega
  apply hx.2
  · intro i; rw [dotProduct_add]; linarith [(abs_le.mp (step i)).2]
  · intro i; rw [dotProduct_sub]; linarith [(abs_le.mp (step i)).1]

lemma evalRow (x y : IV n) (A : Fin m → IV n) (b : IV m) (i : Fin m) :
    nr A b x i ⬝ᵥ (castV y - castV x) =
      (slack A b x i - slack A b y i)/(1+slack A b x i) := by
  rw [nr,smul_dotProduct,smul_eq_mul,realRows,dotProduct_sub,castdot,castdot]
  unfold slack
  push_cast
  ring

lemma estimates {f : Fin n → Fin m} (hx : feasible A b x) (hy : feasible A b y) {c : V n}
    (hc : c ∈ box (rows (nr A b x) f)ᵀ 1 2) :
    c ⬝ᵥ (castV y - castV x) ≤ 2*n ∧
    oneNorm (rows (nr A b x) f *ᵥ (castV y - castV x)) +
      c ⬝ᵥ (castV y - castV x) ≤ 3*n := by
  obtain ⟨t,ht,rfl⟩ := hc
  rw [toLin'_apply,mulVec_transpose,← dotProduct_mulVec]
  let v := rows (nr A b x) f *ᵥ (castV y - castV x)
  have hv (j : Fin n) : v j ≤ 1 := by
    change nr A b x (f j) ⬝ᵥ _ ≤ 1
    rw [evalRow,div_le_iff₀ (by have := sn hx (f j); linarith)]
    linarith [sn hy (f j)]
  have ha (j : Fin n) : t j * v j ≤ 2 ∧ |v j| + t j * v j ≤ 3 := by
    have lo : 1 ≤ t j := ht.1 j
    have hi : t j ≤ 2 := ht.2 j
    rcases le_total 0 (v j) with h|h
    · rw [abs_of_nonneg h]
      constructor <;> nlinarith [hv j]
    · rw [abs_of_nonpos h]
      constructor <;> nlinarith
  change (∑ j, t j * v j) ≤ 2*n ∧ (∑ j, |v j|) + (∑ j, t j * v j) ≤ 3*n
  rw [← Finset.sum_add_distrib]
  constructor
  · simpa [mul_comm] using (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (ha i).1)
  · simpa [mul_comm] using (Finset.sum_le_sum (s:=Finset.univ) fun i _ => (ha i).2)

lemma enclosed {g f : Fin n → Fin m} (hg : Best (realRows A) (rows (realRows A) g))
    (hx : feasible A b x) : box (rows (nr A b x) f)ᵀ 1 2 ⊆
    box (rows (realRows A) g)ᵀ (-(2*n)) (2*n) := by
  rintro _ ⟨t,ht,rfl⟩
  let B := rows (realRows A) g
  choose w hw hc using coeff hg
  let p := fun i => t i * (1+slack A b x (f i))⁻¹
  let z := ∑ i, p i • w (f i)
  refine ⟨z,?_,?_⟩
  · suffices ∀ j, |z j| ≤ 2*n from ⟨fun j => (abs_le.mp (this j)).1, fun j => (abs_le.mp (this j)).2⟩
    intro j
    unfold z
    rw [Finset.sum_apply]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have h (i : Fin n) : |(p i • w (f i)) j| ≤ 2 := by
      have h1 : 1 ≤ t i := ht.1 i
      have h2 : t i ≤ 2 := ht.2 i
      have hs := sn hx (f i)
      have hp : 0 ≤ p i := by unfold p; exact mul_nonneg (by linarith) (by positivity)
      rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hp]
      apply (mul_le_of_le_one_right hp (hc (f i) j)).trans
      unfold p
      rw [← div_eq_mul_inv,div_le_iff₀ (by linarith)]
      linarith
    simpa [mul_comm] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i
  · unfold z
    rw [map_sum,toLin'_apply,mulVec_transpose,vecMul_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,toLin'_apply,mulVec_transpose,hw]
    change p i • realRows A (f i) = t i • nr A b x (f i)
    rw [nr,smul_smul]
end Delta
