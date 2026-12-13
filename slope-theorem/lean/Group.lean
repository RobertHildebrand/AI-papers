import Pieces
open Set
noncomputable section
namespace Slope
variable {V : Type} [NormedAddCommGroup V] {L : AddSubgroup V} {b : V} {π ψ : V → ℝ}

def cost (f : V → ℝ) (l : List V) := (l.map f).sum
omit [NormedAddCommGroup V] in
@[simp] theorem nilCost (f : V → ℝ) : cost f [] = 0 := by simp [cost]
omit [NormedAddCommGroup V] in
@[simp] theorem consCost (f : V → ℝ) (x : V) (l : List V) :
    cost f (x::l) = f x + cost f l := by simp [cost]
omit [NormedAddCommGroup V] in
theorem nonnegCost (h : ∀ x, 0 ≤ π x) (l : List V) : 0 ≤ cost π l := by
  induction l with
  | nil => simp
  | cons x l ih => rw [consCost]; exact add_nonneg (h x) ih

def Valid (L : AddSubgroup V) (b : V) (f : V → ℝ) :=
  (∀ x, 0 ≤ f x) ∧ ∀ l : List V, l.sum - b ∈ L → 1 ≤ cost f l
def MinimalValid (L : AddSubgroup V) (b : V) (f : V → ℝ) :=
  Valid L b f ∧ ∀ u, Valid L b u → (∀ x, u x ≤ f x) → u = f
def Tight (L : AddSubgroup V) (b : V) (f : V → ℝ) (l : List V) :=
  l.sum - b ∈ L ∧ cost f l = 1
def Facet (L : AddSubgroup V) (b : V) (f : V → ℝ) :=
  Valid L b f ∧ ∀ u, Valid L b u → (∀ l, Tight L b f l → Tight L b u l) → u = f

theorem replaceCost (m : MinimalValid L b π) (x : V) (r : List V)
    (hr : r.sum - x ∈ L) : π x ≤ cost π r := by
  classical
  by_contra! lt
  let u := fun y => if y = x then cost π r else π y
  have repl (l : List V) : ∃ t : List V, t.sum - l.sum ∈ L ∧ cost π t = cost u l := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons y l ih =>
      obtain ⟨t,ht,e⟩ := ih
      by_cases h : y = x
      · subst y
        refine ⟨r ++ t,?_,?_⟩
        · rw [List.sum_append,List.sum_cons,add_sub_add_comm]
          exact L.add_mem hr ht
        · simp [cost,u] at e ⊢
          rw [e]
      · exact ⟨y::t,by simpa using ht,by simp [u,h,e]⟩
  have vu : Valid L b u := by
    constructor
    · intro y
      unfold u
      split
      · exact nonnegCost m.1.1 r
      · exact m.1.1 _
    intro l hl
    obtain ⟨t,ht,e⟩ := repl l
    rw [← e]
    exact m.1.2 t (by simpa using L.add_mem ht hl)
  have eq := m.2 u vu (by intro y; unfold u; split <;> subst_vars <;> first | exact lt.le | exact le_rfl)
  exact lt.ne (by simpa [u] using congrFun eq x)

theorem basics (m : MinimalValid L b π) :
    π 0 = 0 ∧ Subadd π ∧ ∀ x, π x + π (b-x) = 1 := by
  have z : π 0 = 0 := le_antisymm (by simpa using replaceCost m 0 [] (by simp)) (m.1.1 0)
  have sa : Subadd π := by
    intro x y
    simpa using replaceCost m (x+y) [x,y] (by simp)
  have cap (x : V) : π x ≤ 1 := by
    let u := fun y => min (π y) 1
    have h (l : List V) : min (cost π l) 1 ≤ cost u l := by
      induction l with
      | nil => simp
      | cons y l ih =>
        rw [consCost,consCost]
        have a := nonnegCost m.1.1 l
        have d := m.1.1 y
        change _ ≤ min (π y) 1 + _
        simp only [min_def] at ih ⊢
        split_ifs at * <;> linarith
    have e := m.2 u ⟨fun y => le_min (m.1.1 y) zero_le_one,
      fun l hl => (le_min (m.1.2 l hl) le_rfl).trans (h l)⟩ (fun y => min_le_left _ _)
    exact (congrFun e x).symm.le.trans (min_le_right _ _)
  refine ⟨z,sa,?_⟩
  intro x
  have lo : 1 ≤ π x + π (b-x) := by simpa using m.1.2 [x,b-x] (by simp)
  apply le_antisymm _ lo
  by_contra! big
  classical
  let d := π x + π (b-x)
  have hd : 1 < d := big
  have pos : 0 < d := by linarith
  let u := fun y => if y = x then π y / d else π y
  have lower (l : List V) : cost π l ≤ cost u l * d := by
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [consCost,consCost,add_mul]
      refine add_le_add ?_ ih
      unfold u
      split
      · rw [div_mul_cancel₀ _ pos.ne']
      · exact le_mul_of_one_le_right (m.1.1 y) hd.le
  have vu : Valid L b u := by
    constructor
    · intro y; unfold u; split
      · exact div_nonneg (m.1.1 y) pos.le
      · exact m.1.1 y
    intro l hl
    by_cases h : x ∈ l
    · obtain ⟨s,t,rfl⟩ := List.append_of_mem h
      have mem : (s ++ t).sum - (b-x) ∈ L := by
        simp only [List.sum_append,List.sum_cons] at hl ⊢
        convert hl using 1; abel
      have e := replaceCost m (b-x) (s++t) mem
      have ge : d ≤ cost π (s ++ x::t) := by
        simp [cost] at e ⊢
        unfold d; linarith
      exact le_of_mul_le_mul_right (by rw [one_mul]; exact ge.trans (lower _)) pos
    · have e : l.map u = l.map π := List.map_congr_left (by
        intro y hy; exact ite_eq_right (by rintro rfl; contradiction))
      simpa only [cost,e] using (show 1 ≤ cost π l from m.1.2 l hl)
  have eq := m.2 u vu (by
    intro y; unfold u; split
    · exact div_le_self (m.1.1 y) hd.le
    · exact le_rfl)
  have hx : 0 < π x := by linarith [cap (b-x)]
  exact (div_lt_self hx hd).ne (by simpa [u] using congrFun eq x)
end Slope
