import Gap
import AllSlots
namespace Sharp
open ContinuousLot Finset
noncomputable section
theorem item (P : Lot.Data) (m N Z : ℕ) (h : Lot.Feasible P m 1 N Z) :
    P.a + P.b ≤ Z := by
  obtain ⟨k,y,_,eq,path⟩ := h
  cases path with
  | done e => rw [Lot.zeroSum] at e; omega
  | @step k _ _ x r w pick _ strict fits rest =>
    specialize strict rfl
    unfold Lot.cap at fits
    rw [Lot.zeroSum,Nat.zero_mul,Nat.add_zero] at fits
    have h := (Nat.le_div_iff_mul_le P.ha).mp (show 1 ≤ y/P.a by omega)
    rw [Nat.one_mul] at h
    rw [Nat.succ_mul] at eq
    omega

def instanceQ (q : ℕ) (hq : 0 < q) : Lot.Data := ⟨q*q,1,q*q,by positivity,by decide⟩
theorem family (q : ℕ) (hq : 0 < q) :
    let s := make q 1 hq one_pos
    let t := 1/((q:ℝ)*q)
    let Z := Lot.search (instanceQ q hq) (q-1) 1 q 0 (1+1*(q*q))
    Fits q q 1 t (clipped s 1 t q) 1 ∧
    1-2/(q:ℝ) ≤ (Z:ℝ)/((q:ℝ)*q) - cost t (clipped s 1 t) q := by
  intro s t Z
  have d : (0:ℝ) < q := by exact_mod_cast hq
  have ht : 0 < t := by unfold t; positivity
  refine ⟨(allSlots s zero_le_one ht hq).1,?_⟩
  have z : q*q+1 ≤ Z :=
    item (instanceQ q hq) (q-1) q Z (Lot.optimum (instanceQ q hq) (q-1) 1 q hq).1
  have zi : (1:ℝ) ≤ (Z:ℝ)/((q:ℝ)*q) := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show q*q ≤ Z by omega)
  have pq : (q:ℝ) ≤ s.P q := by
    have e := mass s q
    change 1*s.P q = roll q (fun j => 1+s.P j) q at e
    rw [one_mul] at e; rw [e]
    unfold roll
    rw [Nat.sub_self]
    calc
      _ = ∑ _j ∈ Ico 0 q, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j _
        have h := (increasing s).monotone (Nat.zero_le j)
        rw [s.zero] at h; linarith
  have q0 : 0 ≤ Q s q := by
    apply sum_nonneg
    intro j _
    simpa [s.zero] using (increasing s).monotone (Nat.zero_le j)
  have l : clipped s 1 t q ≤ 1/(q:ℝ) := by
    refine max_le (by positivity) ?_
    unfold tail
    rw [div_le_div_iff₀ (pos s q hq) d]
    linarith [mul_nonneg (mul_nonneg q0 ht.le) d.le]
  have e : (q:ℝ)*t = 1/(q:ℝ) := by unfold t; field_simp
  unfold cost; rw [e,show 2/(q:ℝ) = 1/(q:ℝ) + 1/(q:ℝ) by ring]; linarith
#print axioms family
end
end Sharp
