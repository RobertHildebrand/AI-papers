import Support
open MeasureTheory Delta Set Matrix
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m} {x : IV n}

def unit (A : Fin m → IV n) (b : IV m) (x : IV n) : Set (V n) :=
  {v | ∀ i, |nr A b x i ⬝ᵥ v| < 1}

theorem unit_open (A : Fin m → IV n) (b : IV m) (x : IV n) : IsOpen (unit A b x) := by
  unfold unit
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun _ =>
    isOpen_lt (continuous_const.dotProduct continuous_id).abs continuous_const

lemma combine {α β r s : ℝ} (ha : |α| < 1) (hb : |β| < 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (sum : r+s=1) : |r*α+s*β| < 1 := by
  rcases lt_or_eq_of_le hr with h|h
  · rw [abs_lt]
    constructor <;> nlinarith [(abs_lt.mp ha).1,(abs_lt.mp ha).2,(abs_lt.mp hb).1,
      (abs_lt.mp hb).2]
  · rw [← h, show s=1 by linarith]
    simpa using hb

theorem unit_cv (A : Fin m → IV n) (b : IV m) (x : IV n) : Convex ℝ (unit A b x) := by
  intro a ha d hd r s hr hs sum i
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact combine (ha i) (hd i) hr hs sum

lemma unit_neg {v : V n} (hv : v ∈ unit A b x) : -v ∈ unit A b x := by
  intro i
  rw [dotProduct_neg,abs_neg]
  exact hv i

theorem polar_test {v : V n} :
    v ∈ unit A b x ↔ ∀ l ∈ body A b x, |l ⬝ᵥ v| < 1 := by
  constructor
  · intro hv
    suffices body A b x ⊆ {l | |l ⬝ᵥ v| < 1} from fun _ hl => this hl
    apply convexHull_min
    · rintro _ (rfl|⟨i,rfl⟩)
      · simp
      · exact hv i
    intro a ha d hd r s hr hs sum
    change |(r • a + s • d) ⬝ᵥ v| < 1
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul]
    exact combine ha hd hr hs sum
  · exact fun h i => h _ (subset_convexHull ℝ _ (Or.inr ⟨i,rfl⟩))

theorem unit_free (hx : irred A b x) {u : IV n} (hu : castV u ∈ unit A b x) : u = 0 := by
  have step (i : Fin m) : |A i ⬝ᵥ u| ≤ b i - A i ⬝ᵥ x := by
    have h := hu i
    rw [nr,smul_dotProduct,smul_eq_mul,realRows,castdot,abs_mul,abs_inv,
      abs_of_pos (show 0 < 1 + slack A b x i by linarith [sn hx.1 i]),
      inv_mul_lt_iff₀ (by linarith [sn hx.1 i]),mul_one] at h
    unfold slack at h
    have hh : |A i ⬝ᵥ u| < 1 + (b i - A i ⬝ᵥ x) := by exact_mod_cast h
    omega
  apply hx.2
  · intro i; rw [dotProduct_add]; linarith [(abs_le.mp (step i)).2]
  · intro i; rw [dotProduct_sub]; linarith [(abs_le.mp (step i)).1]

theorem unit_volume (irr : irred A b x) :
    volume (unit A b x) ≤ (2:ENNReal)^n := by
  let s := unit A b x
  let e := Pi.basisFun ℝ (Fin n)
  have he : volume (ZSpan.fundamentalDomain e) = 1 := by
    have hi : Matrix.of e = (1 : Sq n) := by
      ext i j
      simp [e, Matrix.one_apply, Pi.single_apply,eq_comm]
    rw [ZSpan.volume_fundamentalDomain, hi]
    simp
  have sym : ∀ v ∈ s, -v ∈ s := fun _ => unit_neg
  have cv := unit_cv A b x
  have hm : volume s ≤ volume (ZSpan.fundamentalDomain e) * 2 ^ Module.finrank ℝ (V n) := by
    by_contra! ht
    let : Countable ↥(Submodule.span ℤ (range ⇑e)).toAddSubgroup :=
      inferInstanceAs (Countable ↥(Submodule.span ℤ (range ⇑e)))
    obtain ⟨x,hx,hxs⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (ZSpan.isAddFundamentalDomain' e volume) sym cv ht
    have hx' : (x.val : V n) ∈ Submodule.span ℤ (range ⇑e) := x.property
    rw [Module.Basis.mem_span_iff_repr_mem] at hx'
    choose u hu using hx'
    have hux : castV u = x.val := by
      ext i
      simpa [e,castV] using hu i
    apply hx
    apply Subtype.ext
    change x.val = (0 : V n)
    suffices u = 0 by rw [← hux,this]; ext; simp [castV]
    apply unit_free irr
    rw [hux]; exact hxs
  rwa [he,one_mul,Module.finrank_pi,Fintype.card_fin] at hm
#print axioms unit_open
#print axioms unit_cv
#print axioms polar_test
#print axioms unit_free
#print axioms unit_volume
end Radial
