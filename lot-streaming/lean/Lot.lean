import Std
namespace Lot
abbrev Loads := List Nat
def cnt (q : Nat) (l : Loads) := (l.filter (fun i => decide (q ≤ i))).length
def Dom (l r : Loads) := l.length = r.length ∧ ∀ q, cnt q l ≤ cnt q r

theorem layers (l : Loads) (n : Nat) (h : ∀ i ∈ l, i ≤ n) :
    l.sum = ((List.range n).map fun j => cnt (j+1) l).sum := by
  induction l with
  | nil =>
    generalize List.range n = s
    induction s with
    | nil => rfl
    | cons j js ih => simpa only [List.map_cons, List.sum_cons, cnt, List.filter_nil, List.length_nil, Nat.zero_add] using ih
  | cons x xs ih =>
    have hx := h x (by simp)
    specialize ih (fun i hi => h i (by simp [hi]))
    suffices ∀ k, ((List.range k).map fun j => cnt (j+1) (x::xs)).sum =
        ((List.range k).map fun j => cnt (j+1) xs).sum + min x k by
      rw [this, List.sum_cons, ih, Nat.min_eq_left hx, Nat.add_comm]
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append, hk]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
        cnt, List.filter_cons]
      split <;> simp only [List.length_cons, decide_eq_true_eq] at * <;> omega

theorem total {l r : Loads} (h : Dom l r) : l.sum ≤ r.sum := by
  have bound (s : Loads) : ∀ i ∈ s, i ≤ s.sum := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.mem_cons, List.sum_cons]
      rintro i (rfl | hi)
      · omega
      · have := ih i hi; omega
  let n := l.sum + r.sum
  have lhs := layers l n (fun i hi => Nat.le_trans (bound l i hi) (Nat.le_add_right _ _))
  have rhs := layers r n (fun i hi => Nat.le_trans (bound r i hi) (Nat.le_add_left _ _))
  rw [lhs, rhs]
  generalize List.range n = s
  induction s with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h.2 _) ih

theorem update {l r : Loads} {x z c : Nat} (h : Dom (x::l) (z::r))
    (hz : ∀ i ∈ r, z ≤ i) (w : Nat) (hw : w ≤ c) :
    Dom (w::l) (r ++ [c]) := by
  obtain ⟨len,H⟩ := h
  simp only [List.length_cons] at len
  constructor
  · simp; omega
  intro q
  specialize H q
  by_cases hq : q ≤ z
  · have eq : r.filter (fun i => decide (q ≤ i)) = r :=
      List.filter_eq_self.mpr fun i hi => decide_eq_true (Nat.le_trans hq (hz i hi))
    have le := List.length_filter_le (fun i => decide (q ≤ i)) l
    simp only [cnt, List.filter_append, List.length_append, eq, List.filter_cons]
    split <;> split <;> simp_all <;> omega
  · simp only [cnt, List.filter_cons, List.filter_append, List.length_append,
      decide_eq_true_eq, ite_eq_right hq, List.filter_nil] at H ⊢
    split at H <;> split <;> split <;> simp_all <;> omega

structure Data where
  a : Nat
  b : Nat
  d : Nat
  ha : 0 < a
  hb : 0 < b

variable (P : Data)
def cap (y : Nat) (l : Loads) := (y + l.sum * P.d) / P.a
def Good (y : Nat) (l : Loads) :=
  l ≠ [] ∧ l.Pairwise (· ≤ ·) ∧ ∀ i ∈ l, i ≤ cap P y l

def greedy : Nat → Nat → Loads → Nat
  | 0, _, l => l.sum
  | _+1, _, [] => 0
  | k+1, y, z::r => greedy k (y+P.b) (r ++ [cap P y (z::r)])

theorem advance {y z : Nat} {r : Loads} (g : Good P y (z::r)) :
    Good P (y+P.b) (r ++ [cap P y (z::r)]) ∧
    (z::r).sum ≤ (r ++ [cap P y (z::r)]).sum := by
  have hz := g.2.2 z (by simp)
  have hh : ∀ i ∈ r, i ≤ cap P y (z::r) := fun i hi => g.2.2 i (by simp [hi])
  have hs : (z::r).sum ≤ (r ++ [cap P y (z::r)]).sum := by simp; omega
  refine ⟨⟨by simp, List.pairwise_append.mpr ⟨(List.pairwise_cons.mp g.2.1).2,
    by simp, by simpa using hh⟩, ?_⟩,hs⟩
  intro i hi
  refine Nat.le_trans (m := cap P y (z::r)) ?_ ?_
  · simp at hi; rcases hi with h | rfl
    · exact hh i h
    · exact Nat.le_refl _
  · exact Nat.div_le_div_right (Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_right _ hs))

theorem growth {y : Nat} {l : Loads} (g : Good P y l) (k : Nat) :
    l.sum ≤ greedy P k y l := by
  induction k generalizing y l with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    cases l with
    | nil => exact False.elim (g.1 rfl)
    | cons z r => exact Nat.le_trans (advance P g).2 (ih (advance P g).1)

-- A slot selects any machine x, replaces its load by w, and pays b.
-- The flag pos requires strictly positive sizes. Unused slots may be left at the end.
inductive Path (pos : Bool) (U : Nat) : Nat → Nat → Loads → Prop
  | done {k y l} (eq : l.sum = U) : Path pos U k y l
  | step {k y l x r w} (pick : l.Perm (x::r)) (inc : x ≤ w)
      (strict : pos = true → x < w) (fits : w ≤ cap P y l)
      (rest : Path pos U k (y+P.b) (w::r)) : Path pos U (k+1) y l

theorem upper {k y u U : Nat} {l s : Loads} {pos : Bool}
    (path : Path P pos U k u s) (g : Good P y l) (dom : Dom s l) (hy : u ≤ y) :
    U ≤ greedy P k y l := by
  induction path generalizing y l with
  | done eq => exact eq ▸ Nat.le_trans (total dom) (growth P g _)
  | @step k u s x t w pick inc strict fits rest ih =>
    cases l with
    | nil => exact False.elim (g.1 rfl)
    | cons z r =>
      have h : Dom (x::t) (z::r) := by
        constructor
        · exact pick.length_eq.symm.trans dom.1
        intro q
        unfold cnt
        rw [← (pick.filter _).length_eq]
        exact dom.2 q
      have hc : cap P u s ≤ cap P y (z::r) :=
        Nat.div_le_div_right (Nat.add_le_add hy (Nat.mul_le_mul_right _ (total dom)))
      exact ih (advance P g).1 (update h (List.pairwise_cons.mp g.2.1).1 w
        (Nat.le_trans fits hc)) (Nat.add_le_add_right hy _)

theorem reorder {pos U k y s l} (h : Path P pos U k y s) (e : l.Perm s) :
    Path P pos U k y l := by
  cases h with
  | done eq => exact .done (e.sum_nat.trans eq)
  | step pick inc strict fits rest =>
    exact .step (e.trans pick) inc strict (by unfold cap; rw [e.sum_nat]; exact fits) rest

theorem attain {k y U : Nat} {l : Loads} (g : Good P y l)
    (lo : l.sum ≤ U) (hi : U ≤ greedy P k y l) : Path P false U k y l := by
  induction k generalizing y l with
  | zero => exact .done (Nat.le_antisymm lo hi)
  | succ k ih =>
    cases l with
    | nil => exact False.elim (g.1 rfl)
    | cons z r =>
      let c := cap P y (z::r)
      by_cases e : U ≤ r.sum + c
      · refine .step (.refl _) (w := U-r.sum) ?_ (by simp) ?_ (.done ?_)
        · rw [List.sum_cons] at lo; omega
        · change U-r.sum ≤ c; omega
        · simp; rw [List.sum_cons] at lo; omega
      · have next := ih (advance P g).1 (by simp; unfold c at e; omega) hi
        exact .step (.refl _) (g.2.2 z (by simp)) (by simp) (Nat.le_refl _)
          (reorder P next (List.perm_append_comm (l₁ := [c])))

theorem compress {k y U : Nat} {l : Loads} (h : Path P false U k y l) :
    ∃ j v, j ≤ k ∧ v + j*P.b = y + k*P.b ∧ Path P true U j v l := by
  induction h with
  | @done k y l eq => exact ⟨k,y, Nat.le_refl _,rfl,.done eq⟩
  | @step k y l x r w pick inc strict fits rest ih =>
    obtain ⟨j,v,hj,hv,tail⟩ := ih
    have hmul := Nat.mul_le_mul_right P.b hj
    rw [Nat.succ_mul]
    by_cases he : x = w
    · subst w
      exact ⟨j,v,by omega,by omega,reorder P tail pick⟩
    · refine ⟨j+1,v-P.b,by omega,by rw [Nat.succ_mul]; omega,
        .step pick inc (by omega) ?_ ?_⟩
      · exact Nat.le_trans fits (Nat.div_le_div_right
          (Nat.add_le_add_right (by omega : y ≤ v-P.b) _))
      · rwa [Nat.sub_add_cancel (by omega : P.b ≤ v)]

def empty (m : Nat) := List.replicate (m+1) 0
theorem initial (m y : Nat) : Good P y (empty m) := by
  unfold Good empty
  refine ⟨by simp, ?_, ?_⟩
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.pairwise_cons]
      exact ⟨fun _ _ => Nat.zero_le _, ih⟩
  · intro i hi
    simp at hi
    subst i; exact Nat.zero_le _

def gamma (m k y : Nat) := greedy P k y (empty m)
theorem zeroSum (m : Nat) : (empty m).sum = 0 := by
  unfold empty
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, List.sum_cons, ih]

theorem zeros {m : Nat} {l : Loads} (h : l.length = m+1) : Dom (empty m) l := by
  refine ⟨by simp [empty,h], ?_⟩
  intro q
  cases q with
  | zero => simp [cnt,empty]; rw [List.filter_eq_self.mpr (by simp), h]; omega
  | succ q =>
    unfold cnt empty
    rw [List.filter_eq_nil_iff.mpr (by simp)]
    exact Nat.zero_le _

theorem shift (m k y : Nat) : gamma P m k (y+P.b) ≤ gamma P m (k+1) y := by
  have path := attain P (k := k) (initial P m (y+P.b))
    (growth P (initial P m (y+P.b)) k) (Nat.le_refl _)
  unfold gamma
  have g := initial P m y
  unfold empty at g ⊢
  rw [List.replicate_succ] at g ⊢
  rw [greedy]
  exact upper P path (advance P g).1 (zeros (by simp)) (Nat.le_refl _)

def Accept (m U k B : Nat) := k*P.b ≤ B ∧ U ≤ gamma P m k (B-k*P.b)
def Feasible (m U N B : Nat) := ∃ k y, k ≤ N ∧ y + k*P.b = B ∧ Path P true U k y (empty m)

theorem extend {m U i j B : Nat} (h : Accept P m U i B) (hij : i ≤ j)
    (hb : j*P.b ≤ B) : Accept P m U j B := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i; exact h
  | succ j ih =>
    by_cases e : i = j+1
    · subst i; exact h
    rw [Nat.succ_mul] at hb
    have e := (ih (by omega) (by omega)).2
    refine ⟨by rwa [Nat.succ_mul], ?_⟩
    rw [Nat.succ_mul]
    rw [show B-j*P.b = B-(j*P.b+P.b)+P.b by omega] at e
    exact Nat.le_trans e (shift P m j _)

-- Interval sublevels of the padded objective.
theorem unimodal {m U i j k B : Nat} (hi : Accept P m U i B)
    (hk : Accept P m U k B) (ij : i ≤ j) (jk : j ≤ k) :
    Accept P m U j B :=
  extend P hi ij (Nat.le_trans (Nat.mul_le_mul_right _ jk) hk.1)

theorem deadline (m U N B : Nat) :
    Feasible P m U N B ↔ Accept P m U (min N (B/P.b)) B := by
  constructor
  · rintro ⟨k,y,hk,eq,path⟩
    have hkb : k*P.b ≤ B := by omega
    have eb := (Nat.le_div_iff_mul_le P.hb).mpr hkb
    refine extend P (i := k) ⟨hkb, ?_⟩ (by omega)
      ((Nat.le_div_iff_mul_le P.hb).mp (by omega))
    rw [show B-k*P.b = y by omega]
    exact upper P path (initial P m y) (zeros (by simp [empty])) (Nat.le_refl _)
  · rintro ⟨hb,h⟩
    obtain ⟨j,v,hj,eq,path⟩ := compress P (attain P (initial P m _)
      (by rw [zeroSum]; exact Nat.zero_le _) h)
    exact ⟨j,v,by omega,by omega,path⟩

theorem monotone {m U N B C : Nat} (h : Feasible P m U N B) (le : B ≤ C) :
    Feasible P m U N C := by
  obtain ⟨k,y,hk,eq,path⟩ := h
  apply (deadline P m U N C).mpr
  have hb : k*P.b ≤ C := by omega
  have := (Nat.le_div_iff_mul_le P.hb).mpr hb
  exact extend P (i := k) ⟨hb,upper P path (initial P m _) (zeros (by simp [empty]))
    (by omega)⟩ (by omega) ((Nat.le_div_iff_mul_le P.hb).mp (by omega))

#print axioms deadline
#print axioms unimodal
#print axioms monotone
end Lot
