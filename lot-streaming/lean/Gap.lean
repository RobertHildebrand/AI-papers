import Bridge
import Best
import Search
noncomputable section
namespace Bridge
open ContinuousLot
variable (P : Lot.Data) (m : ℕ) (s : Stream)

theorem crt (x a : ℕ) (ha : 0 < a) :
    (↑(x/a) : ℝ)*a ≤ x ∧ (x:ℝ) ≤ ↑(x/a)*a + a - 1 := by
  have h := Nat.div_add_mod x a
  rw [Nat.mul_comm] at h
  have r := Nat.mod_lt x ha
  constructor
  · exact_mod_cast (show x/a*a ≤ x by omega)
  · have e : (x:ℝ)+1 ≤ ↑(x/a)*a + a := by exact_mod_cast (show x+1 ≤ x/a*a+a by omega)
    linarith

theorem scale (hd : 0 < P.d) (sp : s.p = P.a / (P.d:ℝ)) (y : ℝ) (j : ℕ) :
    cap s (P.b/(P.d:ℝ)) y j * P.a =
    y*P.d + S s (P.b/(P.d:ℝ)) y j*P.d + j*(P.b:ℝ) := by
  have a : (0:ℝ) < P.a := by exact_mod_cast P.ha
  have d : (0:ℝ) < P.d := by exact_mod_cast hd
  unfold cap
  rw [sp]
  field_simp

theorem lower (hd : 0 < P.d) (sp : s.p = P.a / (P.d:ℝ)) (sm : s.m = m+1)
    (y : ℝ) (Y : ℕ) (hy : y*P.d + P.a-1 ≤ Y) (n : ℕ) :
    S s (P.b/(P.d:ℝ)) y n ≤ (Lot.gamma P m n Y : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [rolling,← sumcap,sm]
    apply Finset.sum_le_sum
    intro j hj
    have e := mul_le_mul_of_nonneg_right (ih j (Finset.mem_Ico.mp hj).2)
      (Nat.cast_nonneg (α := ℝ) P.d)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.a by exact_mod_cast P.ha)
    rw [scale P s hd sp]
    have h := (crt (Y+j*P.b+Lot.gamma P m j Y*P.d) P.a P.ha).2
    unfold c
    push_cast at h ⊢
    linarith

theorem upper (hd : 0 < P.d) (sp : s.p = P.a / (P.d:ℝ)) (sm : s.m = m+1)
    (Y n : ℕ) : (Lot.gamma P m n Y : ℝ) ≤ S s (P.b/(P.d:ℝ)) (Y/(P.d:ℝ)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [rolling,← sumcap,sm]
    apply Finset.sum_le_sum
    intro j hj
    have e := mul_le_mul_of_nonneg_right (ih j (Finset.mem_Ico.mp hj).2)
      (Nat.cast_nonneg (α := ℝ) P.d)
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < P.a by exact_mod_cast P.ha)
    rw [scale P s hd sp,div_mul_cancel₀ _ (show (P.d:ℝ) ≠ 0 by positivity)]
    have h := (crt (Y+j*P.b+Lot.gamma P m j Y*P.d) P.a P.ha).1
    unfold c
    push_cast at h ⊢
    linarith

def rounded (y : ℝ) := ⌈y*P.d⌉₊ + (P.a - 1)
theorem rounding (y : ℝ) (hy : 0 ≤ y) :
    y*P.d + P.a-1 ≤ (rounded P y : ℝ) ∧ (rounded P y : ℝ) < y*P.d + P.a := by
  unfold rounded
  rw [Nat.cast_add,Nat.cast_sub P.ha,Nat.cast_one]
  constructor
  · linarith [Nat.le_ceil (y*(P.d:ℝ))]
  · linarith [Nat.ceil_lt_add_one (show 0 ≤ y*(P.d:ℝ) by positivity)]

theorem gapUpper (hd : 0 < P.d) (sp : s.p = P.a / (P.d:ℝ)) (sm : s.m = m+1)
    {U n N : ℕ} (hn : 0 < n) (le : n ≤ N) (hy : 0 ≤ tail s U (P.b/(P.d:ℝ)) n) :
    let y := tail s U (P.b/(P.d:ℝ)) n
    let H := rounded P y + n*P.b
    Lot.Feasible P m U N H ∧ (H:ℝ)/P.d < cost (P.b/(P.d:ℝ)) (tail s U (P.b/(P.d:ℝ))) n + s.p := by
  intro y H
  obtain ⟨l,h⟩ := rounding P y hy
  have e := lower P m s hd sp sm y _ l n
  unfold y at e
  rw [reaches s _ _ hn] at e
  have g : U ≤ Lot.gamma P m n (rounded P y) := by exact_mod_cast e
  obtain ⟨j,v,hj,eq,path⟩ := Lot.compress P (Lot.attain P (Lot.initial P m _)
    (by rw [Lot.zeroSum]; omega) g)
  refine ⟨⟨j,v,by omega,eq,path⟩,?_⟩
  have d : (0:ℝ) < P.d := by exact_mod_cast hd
  change (H:ℝ)/P.d < (n:ℝ)*(P.b/(P.d:ℝ))+y+s.p
  rw [sp,div_lt_iff₀ d]
  unfold H
  push_cast
  rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ d.ne',div_mul_cancel₀ _ d.ne']
  linarith
#print axioms gapUpper

theorem gapBoth (hd : 0 < P.d) (sp : s.p = P.a / (P.d:ℝ)) (sm : s.m = m+1)
    {U N : ℕ} (hu : 0 < U) (hN : 0 < N) :
    let t := P.b/(P.d:ℝ)
    let Z := Lot.search P m U N 0 (P.b+U*P.a)
    ∃ k, 0 < k ∧ k ≤ N ∧ Fits s.m k s.p t (tail s U t k) U ∧
      (∀ i, 0 < i → i ≤ N → ∀ y, Fits s.m i s.p t y U → cost t (tail s U t) k ≤ i*t+y) ∧
      cost t (tail s U t) k ≤ (Z:ℝ)/P.d ∧ (Z:ℝ)/P.d < cost t (tail s U t) k + s.p := by
  intro t Z
  have d : (0:ℝ) < P.d := by exact_mod_cast hd
  have ht : 0 < t := div_pos (by exact_mod_cast P.hb) d
  obtain ⟨k,hk,le,fit,best⟩ := ContinuousLot.optimum s (Nat.cast_nonneg U) ht hN
  have hz : Lot.Feasible P m U N Z ∧ ∀ i, i < Z → ¬Lot.Feasible P m U N i :=
    Lot.optimum P m U N hN
  refine ⟨k,hk,le,fit,best,?_,?_⟩
  · let j := min N (Z/P.b)
    let Y := Z-j*P.b
    have acc : Lot.Accept P m U j Z := (Lot.deadline P m U N Z).mp hz.1
    have good : U ≤ Lot.gamma P m j Y := acc.2
    have hj : 0 < j := by
      by_cases he : j = 0
      · rw [he] at good
        change U ≤ (Lot.empty m).sum at good
        rw [Lot.zeroSum] at good
        omega
      · exact Nat.pos_of_ne_zero he
    have lim : (U:ℝ) ≤ S s t (Y/(P.d:ℝ)) j :=
      le_trans (Nat.cast_le.mpr good) (upper P m s hd sp sm Y j)
    have b : tail s U t j ≤ Y/(P.d:ℝ) := by
      unfold tail
      rw [div_le_iff₀ (pos s j hj)]
      unfold S at lim; linarith
    have e : (Z:ℝ)/P.d = (j:ℝ)*t + Y/(P.d:ℝ) := by
      have he : Z = j*P.b + Y := Nat.add_sub_of_le acc.1 |>.symm
      unfold t
      conv => lhs; rw [he]
      push_cast; ring
    rw [e]
    by_cases h : 0 ≤ tail s U t j
    · exact le_trans (best j hj (min_le_left _ _) _ (fixed s hj ht.le h).1)
        (by linarith)
    · have hh : k ≤ j := by
        by_cases hkj : j ≤ k
        · exact False.elim (h (earlier s ht.le hj hkj fit.1).1)
        · omega
      have hkj : k < j := lt_of_le_of_ne hh (by intro e'; rw [← e'] at h; exact h fit.1)
      have hk' : tail s U t k ≤ t := by
        by_cases b' : t ≤ tail s U t k
        · have hnext := (next s hk).mpr b'
          have d1 := best (k+1) (by omega) (by unfold j at hkj; omega) _
            (fixed s (by omega) ht.le hnext).1
          have d2 := decrease s hk hnext
          unfold cost at d1
          push_cast at d1
          have hmul := recTail s (U:ℝ) t k hk
          have ee : tail s U t k - t = tail s U t (k+1) := by linarith
          rw [ee] at hmul
          have z := (mul_eq_mul_right_iff.mp hmul).resolve_left (ne_of_gt (increasing s (Nat.lt_succ_self k)))
          linarith
        · exact le_of_not_ge b'
      have hcast : (k:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast hkj
      unfold cost
      linarith [mul_le_mul_of_nonneg_right hcast ht.le,show 0 ≤ (Y:ℝ)/P.d by positivity]
  · obtain ⟨f,v⟩ := gapUpper P m s hd sp sm hk le fit.1
    have zle : Z ≤ rounded P (tail s U t k)+k*P.b :=
      le_of_not_gt (fun he => hz.2 _ he f)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr zle) d.le) v
#print axioms gapBoth
end Bridge
