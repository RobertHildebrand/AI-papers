import Equivariant.Geometry

/-! Local functional-equation reductions. The normalized separability lemma
is proved without the literature interval lemma. -/
namespace Equivariant

/-- A continuous additive profile on [0,1] with value zero at 1 is zero.
A maximum argument avoids extending the function outside its interval:
doubling modulo 1 doubles its value, contradicting a positive maximum
of the absolute value. -/
theorem local_additive_zero (a : ℝ → ℝ)
    (ha : ContinuousOn a (Set.Icc 0 1)) (h1 : a 1 = 0)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s+t ≤ 1 → a (s+t) = a s + a t) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, a x = 0 := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ s ∈ Set.Icc (0 : ℝ) 1, a s = 2 * a t := by
    intro t ht
    by_cases h : 2*t ≤ 1
    · refine ⟨t+t, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
      rw [hadd t t ht.1 ht.1 (by linarith)]
      ring
    · refine ⟨2*t-1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
      have hcomp := hadd t (1-t) ht.1 (by linarith [ht.2]) (by linarith)
      have hsplit := hadd (2*t-1) (1-t) (by linarith)
        (by linarith [ht.2]) (by linarith [ht.2])
      rw [show t+(1-t)=1 by ring, h1] at hcomp
      rw [show (2*t-1)+(1-t)=t by ring] at hsplit
      linarith
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) ha.abs
  obtain ⟨s, hs, hdouble⟩ := hd t ht
  have hb : |a s| ≤ |a t| := hmax hs
  have he : |a s| = 2 * |a t| := by rw [hdouble, abs_mul]; norm_num
  have hz : |a t| = 0 := by linarith [abs_nonneg (a t)]
  intro x hx
  apply abs_eq_zero.mp
  have hx' : |a x| ≤ |a t| := hmax hx
  linarith [abs_nonneg (a x)]

def CanonicalAtOrigin (u : Point → ℝ) : Prop :=
  ∀ s t : ℝ, (s,t) ∈ standardTriangle → u (s,t) = u (s,0) + u (0,t)

def CanonicalAtRight (u : Point → ℝ) : Prop :=
  ∀ s t : ℝ, (s,t) ∈ standardTriangle → u (s,t) = u (s+t,0) + u (1-t,t)

/-- The normalized version of the paper's two-separability lemma.
Only the right bottom vertex value is needed. -/
theorem two_separability (u : Point → ℝ)
    (hu : ContinuousOn u standardTriangle)
    (h1 : u (1,0) = 0) :
    (CanonicalAtOrigin u ∧ CanonicalAtRight u) ↔
    (CanonicalAtOrigin u ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, u (s,0) = 0) := by
  constructor
  · rintro ⟨ho, hr⟩
    refine ⟨ho, local_additive_zero (fun s => u (s,0)) ?_ h1 ?_⟩
    · exact hu.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => ⟨hs.1, le_refl 0, by simpa using hs.2⟩)
    · intro s t hs ht hst
      have hmem : (s,t) ∈ standardTriangle := ⟨hs, ht, hst⟩
      have htmem : (0,t) ∈ standardTriangle := ⟨le_refl 0, ht, by linarith⟩
      have hA := ho s t hmem
      have hB := hr s t hmem
      have hC := hr 0 t htmem
      simp only [zero_add] at hC
      linarith
  · rintro ⟨ho, hz⟩
    refine ⟨ho, ?_⟩
    intro s t hst
    have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hst.1, by linarith [hst.2.1, hst.2.2]⟩
    have hsum : s+t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hst.1, hst.2.1], hst.2.2⟩
    have hleft : 1-t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [hst.1, hst.2.2], by linarith [hst.2.1]⟩
    have he := ho (1-t) t ⟨hleft.1, hst.2.1, by linarith⟩
    rw [ho s t hst, hz s hs, hz (s+t) hsum, he, hz (1-t) hleft]
    ring

/-- Functional part of the two-edge reduction after the geometric
normalization. The coefficients include the signs in the paper. -/
theorem two_edge_functional_iff (u : Point → ℝ) (i j : ℝ → ℝ)
    (α β : ℝ) (hi : i 0 = 0) (hj : j 0 = 0) :
    (∀ s t : ℝ, (s,t) ∈ standardTriangle → u (s,t) = α*i s + β*j t) ↔
    ((∀ s ∈ Set.Icc (0 : ℝ) 1, u (s,0) = α*i s) ∧
     (∀ t ∈ Set.Icc (0 : ℝ) 1, u (0,t) = β*j t) ∧ CanonicalAtOrigin u) := by
  constructor
  · intro h
    have ha : ∀ s ∈ Set.Icc (0 : ℝ) 1, u (s,0) = α*i s := by
      intro s hs
      simpa [hj] using h s 0 ⟨hs.1, le_refl 0, by simpa using hs.2⟩
    have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, u (0,t) = β*j t := by
      intro t ht
      simpa [hi] using h 0 t ⟨le_refl 0, ht.1, by simpa using ht.2⟩
    refine ⟨ha, hb, ?_⟩
    intro s t hst
    rw [h s t hst, ha s ⟨hst.1, by linarith [hst.2.1, hst.2.2]⟩,
      hb t ⟨hst.2.1, by linarith [hst.1, hst.2.2]⟩]
  · rintro ⟨ha, hb, ho⟩ s t hst
    rw [ho s t hst, ha s ⟨hst.1, by linarith [hst.2.1, hst.2.2]⟩,
      hb t ⟨hst.2.1, by linarith [hst.1, hst.2.2]⟩]

end Equivariant
