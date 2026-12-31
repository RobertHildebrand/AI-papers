import Equivariant.TriangleDomains

namespace Equivariant

lemma triangle_interior_positive (q : ℕ) (hq : 0  <  q) (i j : ℤ) :
    interior (triangle q i j true)={x : Point |
      (i:ℝ) < q*x.1 ∧ (j:ℝ) < q*x.2 ∧ (q:ℝ)*(x.1+x.2) < i+j+1} := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  let f : Point →L[ℝ] ℝ := (q:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  let g : Point →L[ℝ] ℝ := (q:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : Function.Surjective f := by
    intro t
    refine ⟨(t/q,0),?_⟩
    change (q:ℝ)*(t/q)=t
    field_simp <;> ring
  have hg : Function.Surjective g := by
    intro t
    refine ⟨(0,t/q),?_⟩
    change (q:ℝ)*(t/q)=t
    field_simp <;> ring
  have hfg : Function.Surjective (f+g) := by
    intro t
    refine ⟨(t/q,0),?_⟩
    change (q:ℝ)*(t/q)+(q:ℝ)*0=t
    field_simp <;> ring
  have he : triangle q i j true=f ⁻¹' Set.Ici (i:ℝ) ∩
      (g ⁻¹' Set.Ici (j:ℝ) ∩ (f+g) ⁻¹' Set.Iic ((i:ℝ)+j+1)) := by
    ext x
    rw [triangle_positive_iff q hq]
    simp [f,g,mul_add]
  rw [he,interior_inter,interior_inter,f.interior_preimage hf,g.interior_preimage hg,
    (f+g).interior_preimage hfg,interior_Ici,interior_Ici,interior_Iic]
  ext x
  simp [f,g,mul_add]

lemma triangle_interior_negative (q : ℕ) (hq : 0  <  q) (i j : ℤ) :
    interior (triangle q i j false)={x : Point |
      (q:ℝ)*x.1 < i ∧ (q:ℝ)*x.2 < j ∧ (i:ℝ)+j-1 < q*(x.1+x.2)} := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  let f : Point →L[ℝ] ℝ := (q:ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ
  let g : Point →L[ℝ] ℝ := (q:ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hf : Function.Surjective f := by
    intro t
    refine ⟨(t/q,0),?_⟩
    change (q:ℝ)*(t/q)=t
    field_simp <;> ring
  have hg : Function.Surjective g := by
    intro t
    refine ⟨(0,t/q),?_⟩
    change (q:ℝ)*(t/q)=t
    field_simp <;> ring
  have hfg : Function.Surjective (f+g) := by
    intro t
    refine ⟨(t/q,0),?_⟩
    change (q:ℝ)*(t/q)+(q:ℝ)*0=t
    field_simp <;> ring
  have he : triangle q i j false=f ⁻¹' Set.Iic (i:ℝ) ∩
      (g ⁻¹' Set.Iic (j:ℝ) ∩ (f+g) ⁻¹' Set.Ici ((i:ℝ)+j-1)) := by
    ext x
    rw [triangle_negative_iff q hq]
    simp [f,g,mul_add]
  rw [he,interior_inter,interior_inter,f.interior_preimage hf,g.interior_preimage hg,
    (f+g).interior_preimage hfg,interior_Iic,interior_Iic,interior_Ici]
  ext x
  simp [f,g,mul_add]

lemma integer_cell_unique (i k : ℤ) (t : ℝ)
    (hi : (i:ℝ) < t) (hi' : t < (i:ℝ)+1)
    (hk : (k:ℝ) ≤ t) (hk' : t ≤ (k:ℝ)+1) : i=k := by
  have h1 : (i:ℝ) < (k:ℝ)+1 := lt_of_lt_of_le hi hk'
  have h2 : (k:ℝ) < (i:ℝ)+1 := lt_of_le_of_lt hk hi'
  have h1' : i < k+1 := by exact_mod_cast h1
  have h2' : k < i+1 := by exact_mod_cast h2
  omega

end Equivariant
