import Equivariant.Separability

namespace Equivariant

def CanonicalAtTop (u : Point → ℝ) : Prop :=
  ∀ s t : ℝ, (s,t) ∈ standardTriangle → u (s,t)=u (0,s+t)+u (s,1-s)

def swapPoint (x : Point) : Point := (x.2,x.1)
def mirrorPoint (x : Point) : Point := (1-x.1-x.2,x.2)

lemma swapPoint_mem {x : Point} (hx : x ∈ standardTriangle) : swapPoint x ∈ standardTriangle := by
  change 0 ≤ x.2 ∧ 0 ≤ x.1 ∧ x.2+x.1 ≤ 1
  exact ⟨hx.2.1,hx.1,by linarith [hx.2.2]⟩

lemma mirrorPoint_mem {x : Point} (hx : x ∈ standardTriangle) : mirrorPoint x ∈ standardTriangle := by
  change 0 ≤ 1-x.1-x.2 ∧ 0 ≤ x.2 ∧ (1-x.1-x.2)+x.2 ≤ 1
  exact ⟨by linarith [hx.2.2],hx.2.1,by linarith [hx.1]⟩

lemma origin_swap (u : Point → ℝ) :
    CanonicalAtOrigin (u ∘ swapPoint) ↔ CanonicalAtOrigin u := by
  constructor <;> intro h s t hst
  · have he := h t s (swapPoint_mem hst)
    simpa only [Function.comp_apply,swapPoint,add_comm] using he
  · have he := h t s (swapPoint_mem hst)
    simpa only [Function.comp_apply,swapPoint,add_comm] using he

lemma right_swap (u : Point → ℝ) :
    CanonicalAtRight (u ∘ swapPoint) ↔ CanonicalAtTop u := by
  constructor <;> intro h s t hst
  · have he := h t s (swapPoint_mem hst)
    simpa only [Function.comp_apply,swapPoint,add_comm] using he
  · have he := h t s (swapPoint_mem hst)
    simpa only [Function.comp_apply,swapPoint,add_comm] using he

/-- The second pair of canonical formulas, sharing the left edge. -/
theorem origin_top_separability (u : Point → ℝ)
    (hu : ContinuousOn u standardTriangle) (h1 : u (0,1)=0) :
    (CanonicalAtOrigin u ∧ CanonicalAtTop u) ↔
    (CanonicalAtOrigin u ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, u (0,t)=0) := by
  have hc : ContinuousOn (u ∘ swapPoint) standardTriangle :=
    hu.comp (by unfold swapPoint; fun_prop) (fun _ hx => swapPoint_mem hx)
  have hz : (u ∘ swapPoint) (1,0)=0 := h1
  have h := two_separability (u ∘ swapPoint) hc hz
  simpa only [origin_swap,right_swap,Function.comp_apply,swapPoint] using h

lemma origin_mirror (u : Point → ℝ) :
    CanonicalAtOrigin (u ∘ mirrorPoint) ↔ CanonicalAtRight u := by
  constructor <;> intro h s t hst
  · have he := h (1-s-t) t (mirrorPoint_mem hst)
    simp only [Function.comp_apply,mirrorPoint] at he
    convert he using 1 <;> congr 1 <;> ring
  · have he := h (1-s-t) t (mirrorPoint_mem hst)
    simp only [Function.comp_apply,mirrorPoint]
    convert he using 1 <;> congr 1 <;> ring

lemma top_mirror (u : Point → ℝ) :
    CanonicalAtTop (u ∘ mirrorPoint) ↔ CanonicalAtTop u := by
  constructor <;> intro h s t hst
  · have he := h (1-s-t) t (mirrorPoint_mem hst)
    simp only [Function.comp_apply,mirrorPoint] at he
    rw [add_comm] at he
    convert he using 1 <;> congr 1 <;> ring
  · have he := h (1-s-t) t (mirrorPoint_mem hst)
    simp only [Function.comp_apply,mirrorPoint]
    rw [add_comm] at he
    convert he using 1 <;> congr 1 <;> ring

/-- The third pair of canonical formulas, sharing the slanted edge.
Together with two_separability and origin_top_separability this exhausts
all pairs of distinct vertices of a triangle. -/
theorem right_top_separability (u : Point → ℝ)
    (hu : ContinuousOn u standardTriangle) (h1 : u (0,1)=0) :
    (CanonicalAtRight u ∧ CanonicalAtTop u) ↔
    (CanonicalAtRight u ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, u (1-t,t)=0) := by
  have hc : ContinuousOn (u ∘ mirrorPoint) standardTriangle :=
    hu.comp (by unfold mirrorPoint; fun_prop) (fun _ hx => mirrorPoint_mem hx)
  have hz : (u ∘ mirrorPoint) (0,1)=0 := by simpa [mirrorPoint] using h1
  have h := origin_top_separability (u ∘ mirrorPoint) hc hz
  simpa only [origin_mirror,top_mirror,Function.comp_apply,mirrorPoint,sub_zero] using h

end Equivariant
