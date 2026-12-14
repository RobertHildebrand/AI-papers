import Local
import Pack
import Mathlib.Analysis.Convex.Extreme
noncomputable section
open Matrix Set MeasureTheory
namespace Delta
variable {n m : ℕ} {A : Fin m → IV n} {b : IV m}
def factor (n : ℕ) : ℝ := mult n * (4*(n:ℝ))^n / cubeRad n ^ n
def vertices (A : Fin m → IV n) (b : IV m) :=
  (convexHull ℝ (castV '' {x | feasible A b x})).extremePoints ℝ

lemma overlap {F : Finset (IV n)} (hF : ∀ x ∈ F, irred A b x)
    (f : IV n → Fin n → Fin m)
    (hf : ∀ x ∈ F, Best (nr A b x) (rows (nr A b x) (f x)))
    (c : V n) (G : Finset (IV n)) (hG : G ⊆ F)
    (hc : ∀ x ∈ G, c ∈ box (rows (nr A b x) (f x))ᵀ 1 2) :
    (G.card : ℝ) ≤ mult n := by
  rcases G.eq_empty_or_nonempty with h|⟨z,hz⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    unfold mult rad cubeRad
    positivity
  let B := rows (nr A b z) (f z)
  have iz := hF z (hG hz)
  apply count G (fun x => B *ᵥ (castV x - castV z))
  · intro x hx
    have ix := hF x (hG hx)
    have h₁ := (estimates iz.1 ix.1 (hc z hz)).2
    have h₂ := (estimates ix.1 iz.1 (hc x hx)).1
    rw [dotProduct_sub] at h₁ h₂
    unfold rad
    dsimp [B]
    linarith
  · intro x _ y _ h
    rw [← mulVec_sub,sub_sub_sub_cancel_right,← castsub] at h
    exact sub_eq_zero.mp (isolated iz (hf z (hG hz)) _ h)

theorem finite_bound (b : IV m) {g : Fin n → Fin m}
    (hg : Best (realRows A) (rows (realRows A) g))
    (F : Finset (IV n)) (hF : ∀ x ∈ F, irred A b x) :
    (F.card : ℝ) ≤ factor n * |(rows (realRows A) g).det| := by
  classical
  have hh (x : IV n) : ∃ f, x ∈ F → Best (nr A b x) (rows (nr A b x) f) := by
    by_cases h : x ∈ F
    · obtain ⟨f,hf⟩ := localBest hg (hF x h).1
      exact ⟨f,fun _ => hf⟩
    · exact ⟨g,fun hx => (h hx).elim⟩
  choose f hf using hh
  let B := rows (realRows A) g
  let Q := fun x => box (rows (nr A b x) (f x))ᵀ 1 2
  have hm : 0 ≤ mult n := by unfold mult rad cubeRad; positivity
  have ht := total F Q (box Bᵀ (-(2*n)) (2*n)) (compactBox _ _ _)
    (fun _ _ => compactBox _ _ _) (fun x hx => enclosed hg (hF x hx).1)
    (mult n) hm (overlap hF f hf)
  have hl (x : IV n) (hx : x ∈ F) : cubeRad n ^ n ≤ volume.real (Q x) := by
    unfold Q
    rw [volBox _ _ _ (by norm_num),det_transpose,show (2:ℝ)-1=1 by norm_num,one_pow,mul_one]
    exact mink _ (hf x hx).1 (isolated (hF x hx) (hf x hx))
  have h := (Finset.sum_le_sum hl).trans ht
  rw [Finset.sum_const,nsmul_eq_mul,volBox _ _ _ (by linarith),det_transpose,
    show (2:ℝ)*n - -(2*n) = 4*n by ring] at h
  unfold factor
  rw [div_mul_eq_mul_div,le_div_iff₀ (by unfold cubeRad; positivity)]
  exact h.trans_eq (by dsimp [B]; ring)

theorem extreme_irred : vertices A b ⊆ castV '' {x | irred A b x} := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := extremePoints_convexHull_subset hy
  refine ⟨x,⟨hx,?_⟩,rfl⟩
  intro u hu hv
  have ha : castV (x+u) = castV x + castV u := by ext; simp [castV]
  have he := (mem_extremePoints_iff_left.mp hy).2 _ (subset_convexHull ℝ _ ⟨x+u,hu,rfl⟩)
    _ (subset_convexHull ℝ _ ⟨x-u,hv,rfl⟩)
    (by rw [ha,castsub]; exact mem_openSegment_add_sub _ _)
  rw [ha] at he
  have hz : castV u = 0 := add_left_cancel (he.trans (add_zero _).symm)
  ext i
  simpa [castV] using congrFun hz i

/-- A nonzero full minor witnesses full column rank. D bounds all absolute full
minors, allowing repetitions of rows (which only give zero). -/
theorem linear_delta (A : Fin m → IV n) (b : IV m) (D : ℝ)
    (rank : ∃ f, (rows (realRows A) f).det ≠ 0)
    (bound : ∀ f, |(rows (realRows A) f).det| ≤ D) :
    {x | irred A b x}.Finite ∧ (vertices A b).Finite ∧
    (vertices A b).ncard ≤ {x | irred A b x}.ncard ∧
    ({x | irred A b x}.ncard : ℝ) ≤ factor n * D := by
  classical
  obtain ⟨f,hf⟩ := rank
  obtain ⟨g,hg⟩ := getBest f hf
  let S := {x | irred A b x}
  have hb (T : Set (IV n)) (ht : T ⊆ S) (h : T.Finite) : (T.ncard:ℝ) ≤ factor n * D := by
    have he := finite_bound b hg h.toFinset (fun x hx => ht (h.mem_toFinset.mp hx))
    have hn : 0 ≤ factor n := by unfold factor mult rad cubeRad; positivity
    rw [← h.coe_toFinset,ncard_coe_finset]
    exact he.trans (mul_le_mul_of_nonneg_left (bound g) hn)
  have hs : S.Finite := by
    by_contra h
    obtain ⟨k,hk⟩ := exists_nat_gt (factor n * D)
    obtain ⟨T,ht,hT,hk'⟩ := Set.Infinite.exists_subset_ncard_eq h k
    exact hk.not_ge (by rw [← hk']; exact hb T ht hT)
  let : Finite ↥S := hs
  have hv : vertices A b ⊆ castV '' S := extreme_irred
  exact ⟨hs,(hs.image _).subset hv,(ncard_le_ncard hv (hs.image _)).trans ncard_image_le,
    hb S (by exact fun _ hx => hx) hs⟩
#print axioms linear_delta
end Delta
