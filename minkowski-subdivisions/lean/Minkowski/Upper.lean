import Minkowski.Rounding
namespace Minkowski.Rounding

noncomputable def bin (x : ℝ) : Fin 4 :=
  ⟨⌊4 * Int.fract x⌋₊,by
    have p := Nat.floor_le (show 0 ≤ 4 * Int.fract x by linarith [Int.fract_nonneg x])
    exact_mod_cast (show (⌊4 * Int.fract x⌋₊ : ℝ) < 4 by linarith [Int.fract_lt_one x])⟩

theorem same_bin {a b : ℝ} (h : bin a = bin b) :
    |(a-b) - ((⌊a⌋-⌊b⌋:ℤ):ℝ)| < 1/4 := by
  have e : ⌊4 * Int.fract a⌋₊ = ⌊4 * Int.fract b⌋₊ := congrArg Fin.val h
  have l (x : ℝ) := Nat.floor_le (show 0 ≤ 4 * Int.fract x by linarith [Int.fract_nonneg x])
  have u (x : ℝ) := Nat.lt_floor_add_one (4 * Int.fract x)
  have la := l a
  have ua := u a
  rw [e] at la ua
  rw [Int.cast_sub]
  apply abs_lt.mpr
  constructor <;> linarith [l b,u b,Int.fract_add_floor a,Int.fract_add_floor b]

variable {k : ℕ}
theorem simultaneous {x y : Vec (Fin k)} (v : BraidVertex x y) :
    ∃ N : ℕ, 0 < N ∧ N ≤ 4^k * 4^k ∧
      (∀ i, ∃ n : ℤ, (N:ℝ)*x i = n) ∧ (∀ i, ∃ n : ℤ, (N:ℝ)*y i = n) := by
  let M := 4^k * 4^k
  let code (n : Fin (M+1)) : (Fin k → Fin 4) × (Fin k → Fin 4) :=
    (fun i => bin ((n.val:ℝ)*x i),fun i => bin ((n.val:ℝ)*y i))
  obtain ⟨m,n,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by simp [M])
  have ordered : ∃ a b : Fin (M+1), b.val < a.val ∧ code a = code b := by
    cases lt_or_gt_of_ne hne with
    | inl e => exact ⟨n,m,e,he.symm⟩
    | inr e => exact ⟨m,n,e,he⟩
  obtain ⟨a,b,lt,h⟩ := ordered
  let N := a.val-b.val
  let round (t : ℝ) := ⌊(a.val:ℝ)*t⌋ - ⌊(b.val:ℝ)*t⌋
  have check (t : ℝ) (e : bin (a.val*t) = bin (b.val*t)) :
      |N*t - round t| < 1/4 := by
    unfold N round
    rw [Nat.cast_sub lt.le,sub_mul]
    exact same_bin e
  obtain ⟨f,g⟩ := forced v N (fun i => round (x i)) (fun i => round (y i))
    (fun i => check _ (congrFun (congrArg Prod.fst h) i))
    (fun i => check _ (congrFun (congrArg Prod.snd h) i))
  refine ⟨N,Nat.sub_pos_of_lt lt,?_,fun i => ⟨_,f i⟩,fun i => ⟨_,g i⟩⟩
  change a.val-b.val ≤ M
  omega

theorem factorial_grid (k : ℕ) : Chains.CommonGrid k (4^k * 4^k).factorial := by
  intro x y v i
  obtain ⟨N,p,b,h,_⟩ := simultaneous v
  obtain ⟨m,e⟩ := h i
  obtain ⟨c,hc⟩ := Nat.dvd_factorial p b
  refine ⟨(c:ℤ)*m,?_⟩
  rw [hc,Nat.cast_mul,mul_comm (N:ℝ),mul_assoc,e]
  push_cast
  rfl
end Minkowski.Rounding
