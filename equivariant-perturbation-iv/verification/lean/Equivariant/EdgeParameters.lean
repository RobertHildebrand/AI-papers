import Equivariant.FaceEquations

namespace Equivariant

/-- The only two parameter changes used by an oriented unit edge. -/
def edgeParameter (reverse : Bool) (t : ℝ) : ℝ := if reverse then 1-t else t

lemma edgeParameter_mem (reverse : Bool) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    edgeParameter reverse t ∈ Set.Icc (0:ℝ) 1 := by
  cases reverse <;> simp only [edgeParameter, Bool.false_eq_true, ↓reduceIte]
  · exact ht
  · constructor <;> linarith [ht.1,ht.2]

lemma edgeParameter_involution (reverse : Bool) (t : ℝ) :
    edgeParameter reverse (edgeParameter reverse t)=t := by
  cases reverse <;> simp [edgeParameter]

/-- A signed affine map that carries the whole unit interval into itself
must be either identity or reflection. Surjectivity is not needed. -/
theorem signed_unit_parameter (a b : ℝ) (ha : a=1 ∨ a= -1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, a*t+b ∈ Set.Icc (0:ℝ) 1) :
    ∃ reverse : Bool, ∀ t : ℝ, a*t+b=edgeParameter reverse t := by
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  rcases ha with rfl | rfl
  · have hb : b=0 := by simp only [one_mul, zero_add] at h0 h1; linarith [h0.1,h1.2]
    exact ⟨false,by intro t; simp [hb,edgeParameter]⟩
  · have hb : b=1 := by norm_num at h0 h1; linarith [h0.2,h1.1]
    refine ⟨true,?_⟩
    intro t
    simp only [edgeParameter, ↓reduceIte,hb]
    ring

/-- Distinct primitive edge directions have a dependence with coefficients
of absolute value one. This solves the spatial equation in the last two
parameters; the offsets may be arbitrary real points. -/
theorem distinct_edge_algebra (d e f : EdgeDirection)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (p : Point) :
    ∃ a b c k : ℝ, (a=1 ∨ a= -1) ∧ (c=1 ∨ c= -1) ∧
      ∀ s t u : ℝ,
        s • edgeVector d+t • edgeVector e=u • edgeVector f+p ↔
          t=a*s+b ∧ u=c*s+k := by
  cases d <;> cases e <;> cases f <;> simp_all only [ne_eq,not_true_eq_false]
  all_goals
    simp only [edgeVector, Prod.ext_iff, Prod.smul_mk, Prod.mk_add_mk,
      Prod.fst_add, Prod.snd_add, Prod.fst, Prod.snd,
      smul_eq_mul, mul_one,mul_zero,mul_neg_one]
  · refine ⟨-1,p.1+p.2,1,-p.1,Or.inr rfl,Or.inl rfl,?_⟩
    intro s t u
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · refine ⟨-1,p.1,1,-p.1-p.2,Or.inr rfl,Or.inl rfl,?_⟩
    intro s t u
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · refine ⟨-1,p.1+p.2,-1,p.2,Or.inr rfl,Or.inr rfl,?_⟩
    intro s t u
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · refine ⟨1,-p.2,1,-p.1-p.2,Or.inl rfl,Or.inl rfl,?_⟩
    intro s t u
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · refine ⟨-1,p.1,-1,-p.2,Or.inr rfl,Or.inr rfl,?_⟩
    intro s t u
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · refine ⟨1,p.2,1,-p.1,Or.inl rfl,Or.inl rfl,?_⟩
    intro s t u
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Validity of the first projection fixes the offsets, so three distinct
edge directions really use only t and 1-t, as claimed in the reduction. -/
theorem distinct_edge_parameters (d e f : EdgeDirection)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) (p : Point)
    (hv : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ t ∈ Set.Icc (0:ℝ) 1,
      ∃ u ∈ Set.Icc (0:ℝ) 1,
        s • edgeVector d+t • edgeVector e=u • edgeVector f+p) :
    ∃ r₁ r₂ : Bool, ∀ s t u : ℝ,
      s • edgeVector d+t • edgeVector e=u • edgeVector f+p ↔
        t=edgeParameter r₁ s ∧ u=edgeParameter r₂ s := by
  obtain ⟨a,b,c,k,ha,hc,heq⟩ := distinct_edge_algebra d e f hde hdf hef p
  have hmap : ∀ s ∈ Set.Icc (0:ℝ) 1,
      a*s+b ∈ Set.Icc (0:ℝ) 1 ∧ c*s+k ∈ Set.Icc (0:ℝ) 1 := by
    intro s hs
    obtain ⟨t,ht,u,hu,he⟩ := hv s hs
    obtain ⟨rfl,rfl⟩ := (heq s t u).mp he
    exact ⟨ht,hu⟩
  obtain ⟨r₁,hr₁⟩ := signed_unit_parameter a b ha (fun s hs => (hmap s hs).1)
  obtain ⟨r₂,hr₂⟩ := signed_unit_parameter c k hc (fun s hs => (hmap s hs).2)
  exact ⟨r₁,r₂,fun s t u => by rw [heq,hr₁,hr₂]⟩

end Equivariant
