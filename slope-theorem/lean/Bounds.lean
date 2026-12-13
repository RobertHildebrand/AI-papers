import Geometry
open Filter Topology Set
noncomputable section
namespace Slope
variable {k : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g q : Forms V k}

-- A finite family of active sets suffices to test a homogeneous inequality.
theorem uniform (g q : Forms V k) (tie : ∀ x i j, Wins g i x → Wins g j x → q i x = q j x) :
    ∃ t : ℝ, 0 < t ∧ ∀ i x, Wins g i x → Wins (fun j => g j - t • q j) i x := by
  classical
  let A (i : Idx k) (x : V) : Finset (Idx k) := Finset.univ.filter (fun j => g j x < g i x)
  have mem (i j : Idx k) (x : V) : j ∈ A i x ↔ g j x < g i x := by simp [A]
  have rep (i : Idx k) (s : Finset (Idx k)) :
      ∃ v, Wins g i v ∧ ((∃ x, Wins g i x ∧ A i x = s) → A i v = s) := by
    by_cases h : ∃ x, Wins g i x ∧ A i x = s
    · obtain ⟨x,hx,e⟩ := h; exact ⟨x,hx,fun _ => e⟩
    · exact ⟨0,fun j => by simp,fun e => (h e).elim⟩
  choose v hv using rep
  let R (t : ℝ) : Forms V k := fun j => g j - t • q j
  have near : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i s, Wins (R t) i (v i s) := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro s
    unfold Wins
    apply eventually_all.mpr; intro j
    let x := v i s
    have w : Wins g i x := (hv i s).1
    rcases (w j).eq_or_lt with e|lt
    · have h := tie x j i (fun l => (w l).trans e.ge) w
      exact Eventually.of_forall fun t => by simp [R,← show x = v i s from rfl,e,h]
    · have ct (l : Idx k) : Continuous (fun t : ℝ => R t l x) := by
        simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
        exact continuous_const.sub (continuous_id.mul continuous_const)
      have e : R 0 j x < R 0 i x := by simpa [R] using lt
      exact (((isOpen_lt (ct j) (ct i)).eventually_mem e).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => le_of_lt h
  obtain ⟨t,ht,ok⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and near).exists
  refine ⟨t,ht,?_⟩
  intro i x wx
  suffices H : ∀ n : ℕ, ∀ y, (A i y).card ≤ n → Wins g i y → Wins (R t) i y from
    H _ x le_rfl wx
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y card wy
    by_cases ne : (A i y).Nonempty
    · let u := v i (A i y)
      have same : A i u = A i y := (hv i _).2 ⟨y,wy,rfl⟩
      have pos (j) (hj : j ∈ A i y) : 0 < g i u - g j u :=
        sub_pos.mpr ((mem i j u).mp (same.symm ▸ hj))
      let ratio := fun j => (g i y - g j y) / (g i u - g j u)
      obtain ⟨l,hl,least⟩ := Finset.exists_min_image (A i y) ratio ne
      let r := ratio l
      have hr : 0 < r := div_pos (sub_pos.mpr ((mem i l y).mp hl)) (pos l hl)
      let z := y - r • u
      have eq (j) (hj : j ∉ A i y) : g j z = g i z := by
        have a := le_antisymm (wy j) (le_of_not_gt (mt (mem i j y).mpr hj))
        have b := le_antisymm ((hv i (A i y)).1 j : g j u ≤ g i u)
          (le_of_not_gt (mt (mem i j u).mpr (by rwa [same])))
        change g j u = g i u at b
        simp [z,a,b]
      have wz : Wins g i z := by
        intro j
        by_cases hj : j ∈ A i y
        · have h := (le_div_iff₀ (pos j hj)).mp (show r ≤ ratio j from least j hj)
          simp only [z,map_sub,map_smul,smul_eq_mul]
          linarith
        exact (eq j hj).le
      have sub : A i z ⊂ A i y := by
        constructor
        · intro j hj
          by_contra h
          exact ((mem i j z).mp hj).ne (eq j h)
        · intro h
          have a := (mem i l z).mp (h hl)
          have b : r * (g i u - g l u) = g i y - g l y := div_mul_cancel₀ _ (pos l hl).ne'
          simp only [z,map_sub,map_smul,smul_eq_mul] at a
          linarith
      have small := ih _ (lt_of_lt_of_le (Finset.card_lt_card sub) card) z le_rfl wz
      intro j
      have a := small j
      have b : R t j u ≤ R t i u := ok i (A i y) j
      rw [show z = y - r • u from rfl,map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at a
      linarith [mul_le_mul_of_nonneg_left b hr.le]
    · intro j
      have e := le_antisymm (wy j) (le_of_not_gt fun h => ne ⟨j,(mem i j y).mpr h⟩)
      have h := tie y j i (fun l => (wy l).trans e.ge) wy
      simp [R,e,h]
end Slope
