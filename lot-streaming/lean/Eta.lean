import FloorReal
noncomputable section
namespace FloorReal
open Finset ContinuousLot
variable {m : ℕ} {p t : ℝ} {U : ℕ}
def A (m : ℕ) (p t : ℝ) (U k : ℕ) := {y : ℝ | 0 ≤ y ∧ U ≤ G m p t y k}
def eta (m : ℕ) (p t : ℝ) (U k : ℕ) := sInf (A m p t U k)
theorem least (hm : 0 < m) (hp : 0 < p) (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k) :
    IsLeast (A m p t U k) (eta m p t U k) := by
  have mem : p*U ∈ A m p t U k := by
    refine ⟨by positivity,le_trans ?_ (monoN m p t hp ht (p*U) hk)⟩
    rw [step,zero,ite_eq_left hm]
    simp [C,w,zero,mul_div_cancel_left₀ _ hp.ne']
  have ne : (A m p t U k).Nonempty := ⟨_,mem⟩
  have lb : (0:ℝ) ∈ lowerBounds (A m p t U k) := fun _ h => h.1
  have e : 0 ≤ eta m p t U k := le_csInf ne lb
  have l : eta m p t U k ∈ lowerBounds (A m p t U k) :=
    fun _ h => csInf_le ⟨0,lb⟩ h
  refine ⟨⟨e,?_⟩,l⟩
  obtain ⟨d,hd,stable'⟩ := stable m p t hp (eta m p t U k) k
  obtain ⟨z,hz,h⟩ := exists_lt_of_csInf_lt ne (show sInf (A m p t U k) < eta m p t U k+d from
    lt_add_of_pos_right _ hd)
  have he : G m p t z k = G m p t (eta m p t U k) k := by
    rw [eq,eq m p t (eta m p t U k)]
    exact sum_congr rfl fun j hj => stable' z (l hz) h j (mem_Ico.mp hj).2
  rw [← he]; exact hz.2

def F (m : ℕ) (p t : ℝ) (U k : ℕ) := k*t + eta m p t U k
theorem shape (hm : 0 < m) (hp : 0 < p) (ht : 0 ≤ t) {k : ℕ} (hk : 0 < k) :
    (t ≤ eta m p t U k → F m p t U (k+1) ≤ F m p t U k) ∧
    (eta m p t U k ≤ t → eta m p t U (k+1) = 0) := by
  have a := (least (U := U) hm hp ht hk).1.2
  have b := least (U := U) hm hp ht (Nat.succ_pos k)
  constructor
  · intro l
    have h := shift m p t hp (eta m p t U k-t) k
    rw [sub_add_cancel] at h
    have e := b.2 (show eta m p t U k-t ∈ A m p t U (k+1) from ⟨sub_nonneg.mpr l,le_trans a h⟩)
    unfold F; push_cast; linarith
  · intro l
    have h := shift m p t hp 0 k
    rw [zero_add] at h
    exact le_antisymm (b.2 ⟨le_rfl,le_trans a (le_trans (monoY m p t hp l k) h)⟩) b.1.1

theorem strictRound (s : Stream) (ht : 0 ≤ t) {y : ℝ} (hy : 0 ≤ y) (n : ℕ) :
    ∃ z, 0 ≤ z ∧ z < y+s.p ∧ S s t y n ≤ G s.m s.p t z n := by
  let f := cap s t y
  have finite : ∀ k : ℕ, ∃ z : ℝ, 0 ≤ z ∧ z < y+s.p ∧
      ∀ i < k, (⌈f i⌉₊ : ℝ)*s.p ≤ z+S s t y i+i*t := by
    intro k
    induction k with
    | zero => exact ⟨0,le_rfl,by linarith [s.hp],by simp⟩
    | succ k ih =>
      obtain ⟨z,hz,lt,h⟩ := ih
      have e := monoCap s ht hy
      have lo : 0 ≤ f k := le_trans e.2 (e.1 (Nat.zero_le _))
      have b := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one lo) s.hp
      let a := (⌈f k⌉₊ : ℝ)*s.p-S s t y k-k*t
      have val : f k*s.p = y+S s t y k+k*t := div_mul_cancel₀ _ s.hp.ne'
      refine ⟨max z a,le_trans hz (le_max_left _ _),max_lt lt (by unfold a; linarith),?_⟩
      intro i hi
      by_cases hi' : i < k
      · linarith [h i hi',le_max_left z a]
      have eqi : i = k := by omega
      subst i; have := le_max_right z a; unfold a at *; linarith
  obtain ⟨z,hz,lt,b⟩ := finite n
  refine ⟨z,hz,lt,?_⟩
  suffices ∀ j ≤ n, S s t y j ≤ G s.m s.p t z j from this n le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    rw [← sumcap,eq]
    apply sum_le_sum
    intro i hi
    have l := (mem_Ico.mp hi).2
    have g := ih i l (by omega)
    apply le_trans (Nat.le_ceil (f i))
    apply Nat.cast_le.mpr
    apply Nat.le_floor
    unfold w
    rw [le_div_iff₀ s.hp]
    linarith [b i (by omega)]
#print axioms shape
#print axioms strictRound
end FloorReal
