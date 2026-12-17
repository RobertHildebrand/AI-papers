import Supply
import Polar
open MeasureTheory Delta Set
open scoped Topology
noncomputable section
namespace Radial
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m}

theorem mass_bound (n : ℕ) (U M V : ℝ) (hu : 0 ≤ U)
    (hm : 0 < M) (upper : U ≤ 2^n) (prod : M ≤ 2^n*U*V) :
    M^2/16^n ≤ U*(V^2/2^n) := by
  have eq : (16:ℝ)^n = (2^n:ℝ)^4 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  rw [eq]
  have h : M^2 ≤ (2^n*U*V)^2 := pow_le_pow_left₀ hm.le prod _
  have h' : (2^n*U*V)^2 ≤ (2^n)^3*U*V^2 := by
    calc
      _ = U*((2^n)^2*U*V^2) := by ring
      _ ≤ 2^n*((2^n)^2*U*V^2) := mul_le_mul_of_nonneg_right upper (by positivity)
      _ = _ := by ring
  rw [div_le_iff₀ (by positivity)]
  exact (h.trans h').trans_eq (by field_simp)

def weight (A : Fin m → IV n) (b : IV m) (U : IV n → ℝ) (c : V n) (x : IV n) :=
  U x * overlap (body A b x) c

theorem packed_count (K : Set (V n)) (U : IV n → ℝ) (t : V n → IV n → ℝ)
    (M κ : ℝ) (rank : ∃ g, (rows (realRows A) g).det ≠ 0)
    (hK : IsCompact K) (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0) (hm : 0 < M)
    (inside : ∀ x, irred A b x → body A b x ⊆ K)
    (vol : ∀ x, irred A b x → 0 ≤ U x ∧ U x ≤ 2^n ∧
      M ≤ 2^n*U x*volume.real (body A b x))
    (heights : ∀ c x, irred A b x → 0 < weight A b U c x → 0 ≤ t c x ∧ t c x ≤ 1-clip K c)
    (packing : ∀ c, ∀ G : Finset (IV n), ∀ z : ℝ, 0 ≤ z →
      (∀ x ∈ G, irred A b x ∧ 0 < weight A b U c x ∧ z ≤ t c x) →
      ∀ x ∈ G, (G.card : ℝ)*weight A b U c x ≤ (3-2*clip K c+2*(t c x-z))^n*κ^2) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ volume.real K * g n * κ^2 / (M^2/16^n) := by
  have compact (x : IV n) : IsCompact (body A b x) :=
    ((Set.finite_range (nr A b x)).insert 0).isCompact_convexHull ℝ
  obtain ⟨ri,eq⟩ := radial_integral hK cv h0
  refine weighted_count (volume.restrict K) (weight A b U) t (clip K) _ _ _
    rank (fun _ => min_le_right _ _) (sq_nonneg κ) (by positivity) ?_ ?_ heights packing ri eq.le
  · intro x hx
    exact (supply hK cv (compact x) (inside x hx)).1.const_mul (U x)
  · intro x hx
    obtain ⟨hu,upper,prod⟩ := vol x hx
    unfold weight
    rw [integral_const_mul,(supply hK cv (compact x) (inside x hx)).2]
    exact mass_bound n _ _ _ hu hm upper prod
theorem mahler_count (K : Set (V n)) (U : IV n → ℝ) (t : V n → IV n → ℝ)
    (κ : ℝ) (rank : ∃ g, (rows (realRows A) g).det ≠ 0)
    (hK : IsCompact K) (cv : Convex ℝ K) (h0 : K ∈ 𝓝 0)
    (inside : ∀ x, irred A b x → body A b x ⊆ K)
    (vol : ∀ x, irred A b x → 0 ≤ U x ∧ U x ≤ 2^n ∧
      (4:ℝ)^n / n.factorial ≤ 2^n*U x*volume.real (body A b x))
    (heights : ∀ c x, irred A b x → 0 < weight A b U c x → 0 ≤ t c x ∧ t c x ≤ 1-clip K c)
    (packing : ∀ c, ∀ G : Finset (IV n), ∀ z : ℝ, 0 ≤ z →
      (∀ x ∈ G, irred A b x ∧ 0 < weight A b U c x ∧ z ≤ t c x) →
      ∀ x ∈ G, (G.card : ℝ)*weight A b U c x ≤ (3-2*clip K c+2*(t c x-z))^n*κ^2) :
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ (n.factorial:ℝ)^2 * κ^2 * g n * volume.real K := by
  have H := packed_count K U t _ κ rank hK cv h0 (by positivity) inside vol heights packing
  refine ⟨H.1,H.2.trans_eq ?_⟩
  rw [show (16:ℝ)^n = ((4:ℝ)^n)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
  field_simp
#print axioms mahler_count
#print axioms mass_bound
#print axioms packed_count
end Radial
