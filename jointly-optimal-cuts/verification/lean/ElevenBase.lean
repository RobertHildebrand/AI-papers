import Classification
import Obstruction
open Set
namespace JointCuts
noncomputable section
set_option maxHeartbeats 5000000

def row11 (x y z w : ℝ) : Fin 10 → ℝ :=
  ![x,y,z,w,1/2,1-w,1-z,1-y,1-x,1]

def profile11 (x y z w : ℝ) (i : ZMod 11) : ℝ :=
  ![0,x,y,z,w,1/2,1-w,1-z,1-y,1-x,1] (⟨i.val,i.val_lt⟩ : Fin 11)

def slack11 (x y z w : ℝ) : Fin 12 → ℝ :=
  ![x + x - y,
    x + y - z,
    x + z - w,
    y + y - w,
    y + w - (1-w),
    z + z - (1-w),
    z + (1-x) - x,
    w + (1-y) - x,
    (1/2) + (1-y) - y,
    (1-w) + (1-w) - x,
    (1-w) + (1-z) - y,
    (1-z) + (1-z) - z]

theorem feasible11 {x y z w : ℝ} (h : ∀ i, 0 ≤ slack11 x y z w i) :
    row11 x y z w ∈ groupCuts (10 : ZMod (10+1)) := by
  have h0 : 0 ≤ x + x - y := h 0
  have h1 : 0 ≤ x + y - z := h 1
  have h2 : 0 ≤ x + z - w := h 2
  have h3 : 0 ≤ y + y - w := h 3
  have h4 : 0 ≤ y + w - (1-w) := h 4
  have h5 : 0 ≤ z + z - (1-w) := h 5
  have h6 : 0 ≤ z + (1-x) - x := h 6
  have h7 : 0 ≤ w + (1-y) - x := h 7
  have h8 : 0 ≤ (1/2) + (1-y) - y := h 8
  have h9 : 0 ≤ (1-w) + (1-w) - x := h 9
  have h10 : 0 ≤ (1-w) + (1-z) - y := h 10
  have h11 : 0 ≤ (1-z) + (1-z) - z := h 11
  have all (u : ZMod 11) : ∃ i : Fin 11, u = (i.val : ZMod 11) :=
    ⟨⟨u.val,u.val_lt⟩,(ZMod.natCast_zmod_val u).symm⟩
  refine ⟨profile11 x y z w, ⟨⟨⟨rfl,?_⟩,?_⟩,?_⟩,?_⟩
  · intro u
    obtain ⟨i,rfl⟩ := all u
    fin_cases i
    · change 0 ≤ (0:ℝ); linarith
    · change 0 ≤ x; linarith
    · change 0 ≤ y; linarith
    · change 0 ≤ z; linarith
    · change 0 ≤ w; linarith
    · change 0 ≤ (1/2); linarith
    · change 0 ≤ (1-w); linarith
    · change 0 ≤ (1-z); linarith
    · change 0 ≤ (1-y); linarith
    · change 0 ≤ (1-x); linarith
    · change 0 ≤ (1:ℝ); linarith
  · intro u v
    obtain ⟨i,rfl⟩ := all u
    obtain ⟨j,rfl⟩ := all v
    fin_cases i <;> fin_cases j
    · change (0:ℝ) ≤ (0:ℝ) + (0:ℝ); linarith
    · change x ≤ (0:ℝ) + x; linarith
    · change y ≤ (0:ℝ) + y; linarith
    · change z ≤ (0:ℝ) + z; linarith
    · change w ≤ (0:ℝ) + w; linarith
    · change (1/2) ≤ (0:ℝ) + (1/2); linarith
    · change (1-w) ≤ (0:ℝ) + (1-w); linarith
    · change (1-z) ≤ (0:ℝ) + (1-z); linarith
    · change (1-y) ≤ (0:ℝ) + (1-y); linarith
    · change (1-x) ≤ (0:ℝ) + (1-x); linarith
    · change (1:ℝ) ≤ (0:ℝ) + (1:ℝ); linarith
    · change x ≤ x + (0:ℝ); linarith
    · change y ≤ x + x; linarith
    · change z ≤ x + y; linarith
    · change w ≤ x + z; linarith
    · change (1/2) ≤ x + w; linarith
    · change (1-w) ≤ x + (1/2); linarith
    · change (1-z) ≤ x + (1-w); linarith
    · change (1-y) ≤ x + (1-z); linarith
    · change (1-x) ≤ x + (1-y); linarith
    · change (1:ℝ) ≤ x + (1-x); linarith
    · change (0:ℝ) ≤ x + (1:ℝ); linarith
    · change y ≤ y + (0:ℝ); linarith
    · change z ≤ y + x; linarith
    · change w ≤ y + y; linarith
    · change (1/2) ≤ y + z; linarith
    · change (1-w) ≤ y + w; linarith
    · change (1-z) ≤ y + (1/2); linarith
    · change (1-y) ≤ y + (1-w); linarith
    · change (1-x) ≤ y + (1-z); linarith
    · change (1:ℝ) ≤ y + (1-y); linarith
    · change (0:ℝ) ≤ y + (1-x); linarith
    · change x ≤ y + (1:ℝ); linarith
    · change z ≤ z + (0:ℝ); linarith
    · change w ≤ z + x; linarith
    · change (1/2) ≤ z + y; linarith
    · change (1-w) ≤ z + z; linarith
    · change (1-z) ≤ z + w; linarith
    · change (1-y) ≤ z + (1/2); linarith
    · change (1-x) ≤ z + (1-w); linarith
    · change (1:ℝ) ≤ z + (1-z); linarith
    · change (0:ℝ) ≤ z + (1-y); linarith
    · change x ≤ z + (1-x); linarith
    · change y ≤ z + (1:ℝ); linarith
    · change w ≤ w + (0:ℝ); linarith
    · change (1/2) ≤ w + x; linarith
    · change (1-w) ≤ w + y; linarith
    · change (1-z) ≤ w + z; linarith
    · change (1-y) ≤ w + w; linarith
    · change (1-x) ≤ w + (1/2); linarith
    · change (1:ℝ) ≤ w + (1-w); linarith
    · change (0:ℝ) ≤ w + (1-z); linarith
    · change x ≤ w + (1-y); linarith
    · change y ≤ w + (1-x); linarith
    · change z ≤ w + (1:ℝ); linarith
    · change (1/2) ≤ (1/2) + (0:ℝ); linarith
    · change (1-w) ≤ (1/2) + x; linarith
    · change (1-z) ≤ (1/2) + y; linarith
    · change (1-y) ≤ (1/2) + z; linarith
    · change (1-x) ≤ (1/2) + w; linarith
    · change (1:ℝ) ≤ (1/2) + (1/2); linarith
    · change (0:ℝ) ≤ (1/2) + (1-w); linarith
    · change x ≤ (1/2) + (1-z); linarith
    · change y ≤ (1/2) + (1-y); linarith
    · change z ≤ (1/2) + (1-x); linarith
    · change w ≤ (1/2) + (1:ℝ); linarith
    · change (1-w) ≤ (1-w) + (0:ℝ); linarith
    · change (1-z) ≤ (1-w) + x; linarith
    · change (1-y) ≤ (1-w) + y; linarith
    · change (1-x) ≤ (1-w) + z; linarith
    · change (1:ℝ) ≤ (1-w) + w; linarith
    · change (0:ℝ) ≤ (1-w) + (1/2); linarith
    · change x ≤ (1-w) + (1-w); linarith
    · change y ≤ (1-w) + (1-z); linarith
    · change z ≤ (1-w) + (1-y); linarith
    · change w ≤ (1-w) + (1-x); linarith
    · change (1/2) ≤ (1-w) + (1:ℝ); linarith
    · change (1-z) ≤ (1-z) + (0:ℝ); linarith
    · change (1-y) ≤ (1-z) + x; linarith
    · change (1-x) ≤ (1-z) + y; linarith
    · change (1:ℝ) ≤ (1-z) + z; linarith
    · change (0:ℝ) ≤ (1-z) + w; linarith
    · change x ≤ (1-z) + (1/2); linarith
    · change y ≤ (1-z) + (1-w); linarith
    · change z ≤ (1-z) + (1-z); linarith
    · change w ≤ (1-z) + (1-y); linarith
    · change (1/2) ≤ (1-z) + (1-x); linarith
    · change (1-w) ≤ (1-z) + (1:ℝ); linarith
    · change (1-y) ≤ (1-y) + (0:ℝ); linarith
    · change (1-x) ≤ (1-y) + x; linarith
    · change (1:ℝ) ≤ (1-y) + y; linarith
    · change (0:ℝ) ≤ (1-y) + z; linarith
    · change x ≤ (1-y) + w; linarith
    · change y ≤ (1-y) + (1/2); linarith
    · change z ≤ (1-y) + (1-w); linarith
    · change w ≤ (1-y) + (1-z); linarith
    · change (1/2) ≤ (1-y) + (1-y); linarith
    · change (1-w) ≤ (1-y) + (1-x); linarith
    · change (1-z) ≤ (1-y) + (1:ℝ); linarith
    · change (1-x) ≤ (1-x) + (0:ℝ); linarith
    · change (1:ℝ) ≤ (1-x) + x; linarith
    · change (0:ℝ) ≤ (1-x) + y; linarith
    · change x ≤ (1-x) + z; linarith
    · change y ≤ (1-x) + w; linarith
    · change z ≤ (1-x) + (1/2); linarith
    · change w ≤ (1-x) + (1-w); linarith
    · change (1/2) ≤ (1-x) + (1-z); linarith
    · change (1-w) ≤ (1-x) + (1-y); linarith
    · change (1-z) ≤ (1-x) + (1-x); linarith
    · change (1-y) ≤ (1-x) + (1:ℝ); linarith
    · change (1:ℝ) ≤ (1:ℝ) + (0:ℝ); linarith
    · change (0:ℝ) ≤ (1:ℝ) + x; linarith
    · change x ≤ (1:ℝ) + y; linarith
    · change y ≤ (1:ℝ) + z; linarith
    · change z ≤ (1:ℝ) + w; linarith
    · change w ≤ (1:ℝ) + (1/2); linarith
    · change (1/2) ≤ (1:ℝ) + (1-w); linarith
    · change (1-w) ≤ (1:ℝ) + (1-z); linarith
    · change (1-z) ≤ (1:ℝ) + (1-y); linarith
    · change (1-y) ≤ (1:ℝ) + (1-x); linarith
    · change (1-x) ≤ (1:ℝ) + (1:ℝ); linarith
  · intro u
    obtain ⟨i,rfl⟩ := all u
    fin_cases i
    · change (0:ℝ) + (1:ℝ) = 1; ring
    · change x + (1-x) = 1; ring
    · change y + (1-y) = 1; ring
    · change z + (1-z) = 1; ring
    · change w + (1-w) = 1; ring
    · change (1/2) + (1/2) = 1; ring
    · change (1-w) + w = 1; ring
    · change (1-z) + z = 1; ring
    · change (1-y) + y = 1; ring
    · change (1-x) + x = 1; ring
    · change (1:ℝ) + (0:ℝ) = 1; ring
  · funext i
    fin_cases i <;> rfl

theorem reduce11 {a : Fin 10 → ℝ} (ha : a ∈ groupCuts (10 : ZMod (10+1))) :
    ∃ x y z w, a = row11 x y z w ∧ ∀ i, 0 ≤ slack11 x y z w i := by
  obtain ⟨p,hp,rfl⟩ := ha
  have hz : p 0 = 0 := hp.1.1.1
  have e0 : p 0 + p 10 = 1 := hp.2 0
  have e1 : p 1 + p 9 = 1 := hp.2 1
  have e2 : p 2 + p 8 = 1 := hp.2 2
  have e3 : p 3 + p 7 = 1 := hp.2 3
  have e4 : p 4 + p 6 = 1 := hp.2 4
  have e5 : p 5 + p 5 = 1 := hp.2 5
  refine ⟨p 1,p 2,p 3,p 4,?_,?_⟩
  · funext i
    fin_cases i
    · change p 1 = p 1; linarith
    · change p 2 = p 2; linarith
    · change p 3 = p 3; linarith
    · change p 4 = p 4; linarith
    · change p 5 = (1/2); linarith
    · change p 6 = (1-p 4); linarith
    · change p 7 = (1-p 3); linarith
    · change p 8 = (1-p 2); linarith
    · change p 9 = (1-p 1); linarith
    · change p 10 = (1:ℝ); linarith
  · intro i
    fin_cases i
    · have h : p 2 ≤ p 1 + p 1 := hp.1.2 1 1
      change 0 ≤ p 1 + p 1 - p 2
      linarith
    · have h : p 3 ≤ p 1 + p 2 := hp.1.2 1 2
      change 0 ≤ p 1 + p 2 - p 3
      linarith
    · have h : p 4 ≤ p 1 + p 3 := hp.1.2 1 3
      change 0 ≤ p 1 + p 3 - p 4
      linarith
    · have h : p 4 ≤ p 2 + p 2 := hp.1.2 2 2
      change 0 ≤ p 2 + p 2 - p 4
      linarith
    · have h : p 6 ≤ p 2 + p 4 := hp.1.2 2 4
      change 0 ≤ p 2 + p 4 - (1-p 4)
      linarith
    · have h : p 6 ≤ p 3 + p 3 := hp.1.2 3 3
      change 0 ≤ p 3 + p 3 - (1-p 4)
      linarith
    · have h : p 1 ≤ p 3 + p 9 := hp.1.2 3 9
      change 0 ≤ p 3 + (1-p 1) - p 1
      linarith
    · have h : p 1 ≤ p 4 + p 8 := hp.1.2 4 8
      change 0 ≤ p 4 + (1-p 2) - p 1
      linarith
    · have h : p 2 ≤ p 5 + p 8 := hp.1.2 5 8
      change 0 ≤ (1/2) + (1-p 2) - p 2
      linarith
    · have h : p 1 ≤ p 6 + p 6 := hp.1.2 6 6
      change 0 ≤ (1-p 4) + (1-p 4) - p 1
      linarith
    · have h : p 2 ≤ p 6 + p 7 := hp.1.2 6 7
      change 0 ≤ (1-p 4) + (1-p 3) - p 2
      linarith
    · have h : p 3 ≤ p 7 + p 7 := hp.1.2 7 7
      change 0 ≤ (1-p 3) + (1-p 3) - p 3
      linarith

theorem tight11 {x y z w a b c d : ℝ}
    (he : row11 x y z w ∈ extremePoints ℝ (groupCuts (10 : ZMod (10+1))))
    (hx : ∀ i, 0 ≤ slack11 x y z w i) (ha : ∀ i, 0 ≤ slack11 a b c d i)
    (ht : ∀ i, slack11 x y z w i = 0 → slack11 a b c d i = 0) :
    row11 a b c d = row11 x y z w := by
  obtain ⟨t,ht0,ht1,hs⟩ := finite_slack_scale _ _ hx ha ht
  let f := fun u v : ℝ => (u-t*v)/(1-t)
  have hp : 0 < 1-t := by linarith
  have hw : ∀ i, 0 ≤ slack11 (f x a) (f y b) (f z c) (f w d) i := by
    intro i
    suffices slack11 (f x a) (f y b) (f z c) (f w d) i =
        (slack11 x y z w i - t * slack11 a b c d i)/(1-t) by
      rw [this]
      exact div_nonneg (hs i) hp.le
    fin_cases i <;> simp [slack11,f] <;> field_simp <;> ring
  apply ((mem_extremePoints.mp he).2 _ (feasible11 ha) _ (feasible11 hw) ?_).1
  refine ⟨t,1-t,ht0,hp,by ring,?_⟩
  funext i
  fin_cases i <;> simp [row11,f] <;> field_simp <;> ring

end
end JointCuts
