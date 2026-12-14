import Minkowski.Vertices
namespace Minkowski
/-- y belongs to the closed unit-grid face carrying x. -/
def Near (x y : ℝ) : Prop := ∀ n : ℤ, (x ≤ n → y ≤ n) ∧ ((n:ℝ) ≤ x → (n:ℝ) ≤ y)
theorem Near.neg {x y : ℝ} (h : Near x y) : Near (-x) (-y) := by
  intro n
  have H := h (-n)
  rw [Int.cast_neg] at H
  constructor
  · intro e
    linarith [H.2 (by linarith)]
  · intro e
    linarith [H.1 (by linarith)]

theorem Near.refl (x : ℝ) : Near x x := fun _ => ⟨id,id⟩

noncomputable def lo (x y z : ℝ) := max (⌊x⌋ : ℝ) (z - (⌈y⌉ : ℝ))
noncomputable def hi (x y z : ℝ) := -lo (-x) (-y) (-z)

theorem lo_le_hi {x y z : ℝ} (h : Near (x+y) z) : lo x y z ≤ hi x y z := by
  have a := (h (⌊x⌋ + ⌊y⌋)).2 (by push_cast; linarith [Int.floor_le x,Int.floor_le y])
  have b := (h (⌈x⌉ + ⌈y⌉)).1 (by push_cast; linarith [Int.le_ceil x,Int.le_ceil y])
  push_cast at a b
  simp only [hi,lo,Int.floor_neg,Int.ceil_neg,Int.cast_neg]
  rcases le_total (⌊x⌋:ℝ) (z - (⌈y⌉:ℝ)) with p|p <;>
    rcases le_total (-(⌈x⌉:ℝ)) (-z - -(⌊y⌋:ℝ)) with q|q <;>
    simp only [max_eq_left,max_eq_right,p,q] <;>
    linarith [Int.floor_le x,Int.floor_le y,Int.le_ceil x,Int.le_ceil y]

theorem split_bounds {x y z u : ℝ} (l : lo x y z ≤ u) (r : u ≤ hi x y z) :
    Near x u ∧ Near y (z-u) := by
  simp only [lo,max_le_iff] at l
  simp only [hi,lo,Int.floor_neg,Int.ceil_neg,Int.cast_neg] at r
  have rr : max (-(⌈x⌉:ℝ)) (-z - -(⌊y⌋:ℝ)) ≤ -u := by linarith
  rw [max_le_iff] at rr
  constructor <;> intro n <;> constructor
  · intro h
    have := (Int.cast_le (R := ℝ)).mpr (Int.ceil_le.mpr h)
    linarith [rr.1]
  · intro h
    exact le_trans (Int.cast_le.mpr (Int.le_floor.mpr h)) l.1
  · intro h
    have := (Int.cast_le (R := ℝ)).mpr (Int.ceil_le.mpr h)
    linarith [l.2]
  · intro h
    have := (Int.cast_le (R := ℝ)).mpr (Int.le_floor.mpr h)
    linarith [rr.2]

theorem split_one {x y z : ℝ} (h : Near (x+y) z) :
    ∃ u, Near x u ∧ Near y (z-u) :=
  ⟨_,split_bounds le_rfl (lo_le_hi h)⟩

private theorem bridge {a b c u v w s t r : ℝ} (x : a+b+c = 0)
    (y : u+v+w = 0) (z : s+t+r = 0) (h : Near (a+u) s) :
    s - (⌈u⌉:ℝ) + (⌊b⌋:ℝ) + (⌊c⌋:ℝ) ≤ 0 ∧
    (⌊a⌋:ℝ) + (t - (⌈v⌉:ℝ)) + (r - (⌈w⌉:ℝ)) ≤ 0 := by
  have h1 := (h (⌈u⌉ - ⌊b⌋ - ⌊c⌋)).1 (by
    push_cast; linarith [Int.le_ceil u,Int.floor_le b,Int.floor_le c])
  have h2 := (h (⌊a⌋ - ⌈v⌉ - ⌈w⌉)).2 (by
    push_cast; linarith [Int.floor_le a,Int.le_ceil v,Int.le_ceil w])
  push_cast at h1 h2
  constructor <;> linarith

theorem lo_three {a b c u v w s t r : ℝ} (x : a+b+c = 0)
    (y : u+v+w = 0) (z : s+t+r = 0) (h : Near (a+u) s)
    (k : Near (b+v) t) (g : Near (c+w) r) :
    lo a u s + lo b v t + lo c w r ≤ 0 := by
  obtain ⟨h1,h2⟩ := bridge x y z h
  obtain ⟨k1,k2⟩ := bridge (show b+c+a = 0 by linarith) (show v+w+u = 0 by linarith)
    (show t+r+s = 0 by linarith) k
  obtain ⟨g1,g2⟩ := bridge (show c+a+b = 0 by linarith) (show w+u+v = 0 by linarith)
    (show r+s+t = 0 by linarith) g
  simp only [lo,max_def]
  split_ifs <;> linarith [Int.floor_le a,Int.floor_le b,Int.floor_le c,
    Int.le_ceil u,Int.le_ceil v,Int.le_ceil w]

private theorem allocate {a b c A B C : ℝ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C)
    (l : a+b+c ≤ 0) (r : 0 ≤ A+B+C) :
    ∃ p q, (a ≤ p ∧ p ≤ A) ∧ (b ≤ q ∧ q ≤ B) ∧ (c ≤ -(p+q) ∧ -(p+q) ≤ C) := by
  let p := max a (-B-C)
  have hp : a ≤ p ∧ p ≤ A ∧ p+b+c ≤ 0 ∧ 0 ≤ p+B+C := by
    unfold p
    rw [max_def]
    split <;> constructor <;> try constructor <;> try constructor
    all_goals linarith
  obtain ⟨p1,p2,p3,p4⟩ := hp
  refine ⟨p,max b (-p-C),⟨p1,p2⟩,?_,?_⟩ <;> rw [max_def] <;>
    split <;> constructor <;> linarith

theorem split_two {a b u v s t : ℝ} (h : Near (a+u) s) (k : Near (b+v) t)
    (g : Near ((a+u)-(b+v)) (s-t)) :
    ∃ p q, (Near a p ∧ Near u (s-p)) ∧ (Near b q ∧ Near v (t-q)) ∧
      Near (a-b) (p-q) ∧ Near (u-v) ((s-p)-(t-q)) := by
  have kn := k.neg
  rw [neg_add] at kn
  have gn : Near ((b-a)+(v-u)) (t-s) := by
    convert g.neg using 1 <;> ring
  have L := lo_three (show a + -b + (b-a) = 0 by ring)
    (show u + -v + (v-u) = 0 by ring) (show s + -t + (t-s) = 0 by ring) h kn gn
  have back {x y z : ℝ} (hx : Near (x+y) z) : Near (-x + -y) (-z) := by
    simpa only [neg_add] using hx.neg
  have R := lo_three (show -a + -(-b) + -(b-a) = 0 by ring)
    (show -u + -(-v) + -(v-u) = 0 by ring) (show -s + -(-t) + -(t-s) = 0 by ring)
    (back h) (back kn) (back gn)
  obtain ⟨p,q,pa,qb,dc⟩ := allocate (lo_le_hi h) (lo_le_hi kn) (lo_le_hi gn) L
    (by unfold hi; linarith)
  have Q := split_bounds qb.1 qb.2
  have D := split_bounds dc.1 dc.2
  refine ⟨p,-q,split_bounds pa.1 pa.2,⟨?_,?_⟩,?_,?_⟩
  · simpa using Q.1.neg
  · convert Q.2.neg using 1 <;> ring
  · convert D.1.neg using 1 <;> ring
  · convert D.2.neg using 1 <;> ring
end Minkowski
