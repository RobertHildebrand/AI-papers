import Equivariant.FaceEquations

namespace Equivariant

def integerEdgeVector : EdgeDirection → ℤ × ℤ
  | .horizontal => (1,0)
  | .vertical => (0,1)
  | .diagonal => (1,-1)

lemma primitive_pair_unimodular (a b : EdgeDirection) (h : a ≠ b) :
    (integerEdgeVector a).1*(integerEdgeVector b).2-
      (integerEdgeVector a).2*(integerEdgeVector b).1=1 ∨
    (integerEdgeVector a).1*(integerEdgeVector b).2-
      (integerEdgeVector a).2*(integerEdgeVector b).1= -1 := by
  cases a <;> cases b <;> simp_all [integerEdgeVector]

/-- Reversing either edge preserves unimodularity. -/
lemma signed_pair_unimodular (a b : ℤ × ℤ) (s t : ℤ)
    (hdet : a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    (s*a.1)*(t*b.2)-(s*a.2)*(t*b.1)=1 ∨
    (s*a.1)*(t*b.2)-(s*a.2)*(t*b.1)= -1 := by
  have he : (s*a.1)*(t*b.2)-(s*a.2)*(t*b.1) = s*t*(a.1*b.2-a.2*b.1) := by ring
  rw [he]
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    rcases hdet with hd | hd <;> simp [hd]

/-- Inverse coordinates in a unimodular integer basis are integers.
This is the arithmetic step in normalizing a two-edge--triangle relation. -/
theorem unimodular_coordinates (a b p z : ℤ × ℤ) (s t : ℝ)
    (hdet : a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1)
    (h1 : (z.1:ℝ)=(p.1:ℝ)+s*a.1+t*b.1)
    (h2 : (z.2:ℝ)=(p.2:ℝ)+s*a.2+t*b.2) :
    ∃ i j : ℤ, s=(i:ℝ) ∧ t=(j:ℝ) := by
  let D : ℤ := a.1*b.2-a.2*b.1
  let S : ℤ := (z.1-p.1)*b.2-(z.2-p.2)*b.1
  let T : ℤ := a.1*(z.2-p.2)-a.2*(z.1-p.1)
  have hS : s*(D:ℝ)=(S:ℝ) := by
    dsimp [D,S]
    push_cast
    linear_combination -(b.2:ℝ)*h1+(b.1:ℝ)*h2
  have hT : t*(D:ℝ)=(T:ℝ) := by
    dsimp [D,T]
    push_cast
    linear_combination (a.2:ℝ)*h1-(a.1:ℝ)*h2
  refine ⟨D*S,D*T,?_,?_⟩
  · rw [Int.cast_mul]
    rcases hdet with hd | hd
    · have hD : (D:ℝ)=1 := by exact_mod_cast hd
      rw [hD] at hS ⊢
      linarith
    · have hD : (D:ℝ)= -1 := by exact_mod_cast hd
      rw [hD] at hS ⊢
      linarith
  · rw [Int.cast_mul]
    rcases hdet with hd | hd
    · have hD : (D:ℝ)=1 := by exact_mod_cast hd
      rw [hD] at hT ⊢
      linarith
    · have hD : (D:ℝ)= -1 := by exact_mod_cast hd
      rw [hD] at hT ⊢
      linarith

lemma integer_in_unit_interval (s : ℝ) (h : ∃ i : ℤ, s=(i:ℝ))
    (hs : s ∈ Set.Icc (0:ℝ) 1) : s=0 ∨ s=1 := by
  obtain ⟨i,rfl⟩ := h
  have hi0 : 0 ≤ i := by exact_mod_cast hs.1
  have hi1 : i ≤ 1 := by exact_mod_cast hs.2
  have hi : i=0 ∨ i=1 := by omega
  rcases hi with rfl | rfl <;> simp

/-- An integer point of the unit square is one of its four corners. -/
theorem unimodular_square_corners (a b p z : ℤ × ℤ) (s t : ℝ)
    (hdet : a.1*b.2-a.2*b.1=1 ∨ a.1*b.2-a.2*b.1= -1)
    (h1 : (z.1:ℝ)=(p.1:ℝ)+s*a.1+t*b.1)
    (h2 : (z.2:ℝ)=(p.2:ℝ)+s*a.2+t*b.2)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (s=0 ∨ s=1) ∧ (t=0 ∨ t=1) := by
  obtain ⟨i,j,hi,hj⟩ := unimodular_coordinates a b p z s t hdet h1 h2
  exact ⟨integer_in_unit_interval s ⟨i,hi⟩ hs,
    integer_in_unit_interval t ⟨j,hj⟩ ht⟩

abbrev SquareCorner := Bool × Bool

/-- Three distinct corners are precisely all corners other than one.
This is an exhaustive four-point computation, checked by Lean's kernel. -/
theorem three_corners_omit_one : ∀ a b c : SquareCorner,
    a ≠ b → a ≠ c → b ≠ c →
    ∃ missing : SquareCorner, ∀ d : SquareCorner,
      d ≠ missing ↔ d=a ∨ d=b ∨ d=c := by
  intro a b c hab hac hbc
  rcases a with ⟨a₁,a₂⟩
  rcases b with ⟨b₁,b₂⟩
  rcases c with ⟨c₁,c₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;>
    simp_all
  all_goals first
    | exact ⟨(false,false),by decide⟩
    | exact ⟨(false,true),by decide⟩
    | exact ⟨(true,false),by decide⟩
    | exact ⟨(true,true),by decide⟩

/-- Flipping whichever coordinates are needed sends the omitted corner to
(1,1), and sends the remaining corners to the standard triangle vertices. -/
def cornerFlip (missing c : SquareCorner) : SquareCorner :=
  (c.1 == missing.1,c.2 == missing.2)

theorem cornerFlip_normalizes : ∀ missing c : SquareCorner,
    c ≠ missing ↔ cornerFlip missing c=(false,false) ∨
      cornerFlip missing c=(true,false) ∨ cornerFlip missing c=(false,true) := by decide

theorem cornerFlip_injective : ∀ missing : SquareCorner, Function.Injective (cornerFlip missing) := by decide

theorem cornerFlip_involution : ∀ missing c : SquareCorner,
    cornerFlip missing (cornerFlip missing c)=c := by decide

end Equivariant
