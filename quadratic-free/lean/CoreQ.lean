import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open Set
open scoped RealInnerProductSpace
namespace QFree
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def B (z w : E × F) := ⟪z.1,w.1⟫ - ⟪z.2,w.2⟫
def q (z : E × F) := B z z
def Safe (C : Set (E × F)) := ∀ w ∈ C, 0 ≤ q w
structure Cone (C : Set (E × F)) : Prop where
  zero : 0 ∈ C
  add : ∀ {x y}, x ∈ C → y ∈ C → x + y ∈ C
  scale : ∀ {x} (t : ℝ), 0 ≤ t → x ∈ C → t • x ∈ C

def MaxSafe (C : Set (E × F)) :=
  Cone C ∧ Safe C ∧ ∀ D, Cone D → Safe D → C ⊆ D → D ⊆ C
def Valid (C : Set (E × F)) (z : E × F) := ∀ w ∈ C, 0 ≤ B z w
def Hull (C : Set (E × F)) := {w | ∀ z ∈ C, q z = 0 → 0 ≤ B z w}

variable {C : Set (E × F)} {z w : E × F}
lemma expand (x y : E × F) (t : ℝ) :
    q (x + t • y) = q x + 2*t*B y x + t^2*q y := by
  simp only [q, B, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_comm x.1 y.1, real_inner_comm x.2 y.2]
  ring

lemma contact (c : Cone C) (s : Safe C) (hz : z ∈ C) (e : q z = 0) :
    Valid C z := by
  intro w hw
  by_contra! h
  let t := (q w + 1) / (-(2 * B z w))
  have ht : 0 < t := div_pos (by linarith [s w hw]) (by linarith)
  have eq : t * (-(2 * B z w)) = q w + 1 := div_mul_cancel₀ _ (by linarith)
  have k := s _ (c.add hw (c.scale t ht.le hz))
  rw [expand, e] at k
  linarith

lemma extendNull (m : MaxSafe C) (e : q z = 0) (v : Valid C z) : z ∈ C := by
  let D := {p | ∃ x ∈ C, ∃ t : ℝ, 0 ≤ t ∧ p = x + t • z}
  have sub : C ⊆ D := fun x h => ⟨x,h,0,le_rfl,by simp⟩
  have d : Cone D := by
    refine ⟨sub m.1.zero, ?_, ?_⟩
    · rintro _ _ ⟨x,hx,t,ht,rfl⟩ ⟨y,hy,u,hu,rfl⟩
      exact ⟨_, m.1.add hx hy, t+u,add_nonneg ht hu,by rw [add_smul, add_add_add_comm]⟩
    · rintro _ a ha ⟨x,hx,t,ht,rfl⟩
      exact ⟨_,m.1.scale a ha hx,a*t,mul_nonneg ha ht,by rw [smul_add,mul_smul]⟩
  have s : Safe D := by
    rintro _ ⟨x,hx,t,ht,rfl⟩
    rw [expand,e,mul_zero,add_zero]
    exact add_nonneg (m.2.1 x hx) (mul_nonneg (by positivity) (v x hx))
  exact m.2.2 D d s sub ⟨0,m.1.zero,1,zero_le_one,by simp⟩

lemma hullCone (C : Set (E × F)) : Cone (Hull C) := by
  constructor
  · intro z _ _
    simp [B]
  · intro x y hx hy z hz e
    have h := hx z hz e
    have k := hy z hz e
    simp only [B, Prod.fst_add, Prod.snd_add, inner_add_right] at *
    linarith
  · intro x t ht hx z hz e
    have h := mul_nonneg ht (hx z hz e)
    simp only [B, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right] at *
    linarith

lemma ofHull (c : Cone C) (s : Safe C) (h : Hull C ⊆ C) : MaxSafe C := by
  refine ⟨c,s,?_⟩
  intro D d r sub w hw
  exact h (fun z hz e => contact d r (sub hz) e w hw)

end QFree
