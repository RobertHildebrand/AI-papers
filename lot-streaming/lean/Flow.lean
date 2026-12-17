import Formula
open Finset
noncomputable section
namespace ContinuousLot

def Step (l r : List ℝ) (c : ℝ) : Prop :=
  ∃ old new rest, l.Perm (old::rest) ∧ r.Perm (new::rest) ∧ old ≤ new ∧ new ≤ c

def ex (z x : ℝ) := max (x-z) 0

theorem stepEx {l r : List ℝ} {c : ℝ} (h : Step l r c) (z : ℝ) :
    (r.map (ex z)).sum ≤ (l.map (ex z)).sum + ex z c := by
  obtain ⟨x,y,s,p,q,_,le⟩ := h
  rw [(q.map _).sum_eq,(p.map _).sum_eq]
  simp only [List.map_cons,List.sum_cons]
  have hc : ex z y ≤ ex z c := max_le_max (sub_le_sub_right le _) le_rfl
  have hx : 0 ≤ ex z x := le_max_right _ _
  linarith

theorem exSum (l : List ℝ) (z : ℝ) :
    l.sum ≤ l.length*z + (l.map (ex z)).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.sum_cons,List.map_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have hx : x-z ≤ ex z x := le_max_left _ _
    linarith

def Trace (m n : ℕ) (l : ℕ → List ℝ) (c : ℕ → ℝ) :=
  l 0 = List.replicate m 0 ∧ ∀ j < n, Step (l j) (l (j+1)) (c j)

theorem windowBound {m n : ℕ} {l : ℕ → List ℝ} {c : ℕ → ℝ}
    (h : Trace m n l c) (hc : Monotone c) (h0 : 0 ≤ c 0) :
    (l n).sum ≤ roll m c n := by
  have aux (z : ℝ) (hz : 0 ≤ z) (k : ℕ) (hk : k ≤ n) :
      (l k).length = m ∧ ((l k).map (ex z)).sum ≤ ∑ j ∈ range k, ex z (c j) := by
    induction k with
    | zero =>
      rw [h.1]
      simp [ex,hz]
    | succ k ih =>
      obtain ⟨len,le⟩ := ih (by omega)
      have e := h.2 k hk
      refine ⟨?_,?_⟩
      · obtain ⟨x,y,s,p,q,_⟩ := e
        rw [q.length_eq,List.length_cons]
        rw [p.length_eq,List.length_cons] at len
        exact len
      rw [sum_range_succ]
      exact le_trans (stepEx e _) (by linarith)
  let k := n-m
  let z := if n < m then (0:ℝ) else c k
  have hz : 0 ≤ z := by unfold z; split; exact le_rfl; exact le_trans h0 (hc (Nat.zero_le _))
  obtain ⟨len,le⟩ := aux z hz n le_rfl
  have low : ∑ j ∈ range k, ex z (c j) = 0 := by
    apply sum_eq_zero
    intro j hj
    have hj' := mem_range.mp hj
    have hm : ¬n < m := by unfold k at hj'; omega
    simp [ex,z,hm,sub_nonpos.mpr (hc hj'.le)]
  have high : ∑ j ∈ Ico k n, ex z (c j) = roll m c n - ((n-k : ℕ):ℝ)*z := by
    calc
      _ = ∑ j ∈ Ico k n, (c j-z) := by
        apply sum_congr rfl
        intro j hj
        apply max_eq_left
        apply sub_nonneg.mpr
        unfold z
        split
        · exact le_trans h0 (hc (Nat.zero_le _))
        · exact hc (mem_Ico.mp hj).1
      _ = _ := by rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico]; rfl
  rw [← sum_range_add_sum_Ico _ (show k ≤ n by unfold k; omega),low,high] at le
  have e := exSum (l n) z
  rw [len] at e
  by_cases b : n < m
  · have zz : z = 0 := ite_eq_left b
    rw [zz] at e le
    linarith
  · rw [show n-k = m by unfold k; omega] at le
    linarith

def queue (m n : ℕ) (c : ℕ → ℝ) :=
  List.ofFn fun j : Fin m => if n+j.val < m then (0:ℝ) else c (n+j.val-m)

theorem transition {m : ℕ} (hm : 0 < m) (n : ℕ) (c : ℕ → ℝ) :
    ∃ rest, queue m n c = (if n < m then 0 else c (n-m))::rest ∧
      (queue m (n+1) c).Perm (c n::rest) := by
  cases m with
  | zero => omega
  | succ m =>
    unfold queue
    rw [List.ofFn_succ,List.ofFn_succ']
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ,Fin.val_castSucc,Fin.val_last,
      List.concat_eq_append]
    simp only [show ∀ j, n+1+j = n+(j+1) by intro j; omega,
      show ¬ n+(m+1) < m+1 by omega,ite_false,Nat.add_sub_cancel]
    exact ⟨_,rfl,List.perm_append_comm (l₂ := [c n])⟩
end ContinuousLot
