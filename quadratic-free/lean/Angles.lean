import LocalQ
namespace QFree

/-- The common diagonal interval for two spherical triangles, in half-turn units. -/
theorem diagonal (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (ua : a < 1) (ub : b < 1) (uc : c < 1) (ud : d < 1) (e : a+b+c+d = 2) :
    ∃ r : ℝ, |a-b| < r ∧ |c-d| < r ∧ r < a+b ∧ r < c+d ∧
      a+b+r < 2 ∧ c+d+r < 2 ∧ 0 < r ∧ r < 1 := by
  have h : max |a-b| |c-d| < min (a+b) (c+d) := by
    simp only [max_lt_iff,lt_min_iff,abs_lt]
    repeat' first | constructor | linarith
  obtain ⟨r,h1,h2⟩ := exists_between h
  obtain ⟨x,y⟩ := max_lt_iff.mp h1
  obtain ⟨z,w⟩ := lt_min_iff.mp h2
  exact ⟨r,x,y,z,w,by linarith,by linarith,lt_of_le_of_lt (abs_nonneg _) x,by linarith⟩

/-- A signed walk from x to y whose visited points all lie in [l,h]. -/
def Walk (l h : ℤ) : List ℤ → ℤ → ℤ → Prop
  | [], x, y => l ≤ x ∧ x ≤ h ∧ x = y
  | a::as, x, y => l ≤ x ∧ x ≤ h ∧ (Walk l h as (x+a) y ∨ Walk l h as (x-a) y)

def Reach : List ℤ → ℤ → ℤ → Prop
  | [], x, y => x = y
  | a::as, x, y => Reach as (x+a) y ∨ Reach as (x-a) y

theorem walkReach (l h x y : ℤ) (w : List ℤ) (k : Walk l h w x y) : Reach w x y := by
  induction w generalizing x with
  | nil => exact k.2.2
  | cons a w ih =>
    exact Or.imp (ih _) (ih _) k.2.2

lemma walkBound (l h x y : ℤ) (w : List ℤ) (pos : ∀ i ∈ w, 0 < i)
    (k : Reach w x y) (lo : l ≤ x-w.sum) (hi : x+w.sum ≤ h) : Walk l h w x y := by
  have p : 0 ≤ w.sum := List.sum_nonneg (fun i a => (pos i a).le)
  induction w generalizing x with
  | nil => simp [Walk,Reach] at *; omega
  | cons a w ih =>
    have pp : ∀ i ∈ w, 0 < i := fun i h => pos i (by simp [h])
    have pa := pos a (by simp)
    have pw := List.sum_nonneg (fun i h => (pp i h).le)
    simp only [List.sum_cons] at *
    refine ⟨by omega,by omega,?_⟩
    rcases k with k|k
    · exact Or.inl (ih _ pp k (by omega) (by omega) pw)
    · exact Or.inr (ih _ pp k (by omega) (by omega) pw)

lemma reachBound (x : ℤ) (w : List ℤ) (pos : ∀ i ∈ w, 0 < i)
    (k : Reach w x 0) : -w.sum ≤ x ∧ x ≤ w.sum := by
  induction w generalizing x with
  | nil => simp [Reach] at *; omega
  | cons a w ih =>
    have pp : ∀ i ∈ w, 0 < i := fun i h => pos i (by simp [h])
    have pa := pos a (by simp)
    simp only [List.sum_cons]
    rcases k with k|k
    · have := ih _ pp k; omega
    · have := ih _ pp k; omega

theorem partitionWalk (w : List ℤ) (pos : ∀ i ∈ w, 0 < i) (m n : ℤ)
    (hm : m = w.sum+1) (hn : n = 4*m) :
    Reach w 0 0 ↔ ∃ l h, 2*(h-l) < 2*m+2*n+w.sum ∧ Walk l h (m::m::n::n::w) 0 0 := by
  have p : 0 ≤ w.sum := List.sum_nonneg (fun i a => (pos i a).le)
  constructor
  · intro r
    refine ⟨-w.sum,n,by omega,by omega,by omega,Or.inl ⟨by omega,by omega,Or.inr
      ⟨by omega,by omega,Or.inl ⟨by omega,by omega,Or.inr ?_⟩⟩⟩⟩
    simp only [zero_add,sub_self]
    exact walkBound _ _ _ _ w pos r (by omega) (by omega)
  · rintro ⟨l,h,_,k⟩
    have a := walkReach _ _ _ _ _ k
    simp only [Reach] at a
    rcases a with (( (a|a) | (a|a)) | ((a|a) | (a|a))) | (((a|a) | (a|a)) | ((a|a) | (a|a)))
    all_goals
      have := reachBound _ w pos a
      convert a using 1; omega

#print axioms partitionWalk
#print axioms diagonal
end QFree
