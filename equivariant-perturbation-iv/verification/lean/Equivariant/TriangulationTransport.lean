import Equivariant.Geometry

namespace Equivariant

lemma triangle_translate {q : ℕ} {i j k l : ℤ} {positive : Bool} {x : Point}
    (hx : x ∈ triangle q i j positive) :
    x + ((k : ℝ)/q, (l : ℝ)/q) ∈ triangle q (i+k) (j+l) positive := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, ?_⟩
  ext <;> simp only [Int.cast_add, Prod.fst_add, Prod.snd_add] <;> ring

lemma triangle_reflect {q : ℕ} {i j k l : ℤ} {positive : Bool} {x : Point}
    (hx : x ∈ triangle q i j positive) :
    -x + ((k : ℝ)/q, (l : ℝ)/q) ∈ triangle q (k-i) (l-j) (!positive) := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨y, hy, ?_⟩
  cases positive <;> ext <;>
    simp [Int.cast_sub] <;> ring

/-- Integer shifts of refined grid indices preserve the triangulation. -/
theorem piecewiseAffine_translate (q : ℕ) (u : Point → ℝ)
    (hu : PiecewiseAffine q u) (k l : ℤ) :
    PiecewiseAffine q (fun x => u (x + ((k : ℝ)/q, (l : ℝ)/q))) := by
  refine ⟨hu.1.comp (continuous_id.add continuous_const), ?_⟩
  intro i j positive
  obtain ⟨a,b,c,h⟩ := hu.2 (i+k) (j+l) positive
  refine ⟨a,b,a*((k : ℝ)/q)+b*((l : ℝ)/q)+c, ?_⟩
  intro x hx
  dsimp only
  rw [h _ (triangle_translate hx)]
  simp only [Prod.fst_add, Prod.snd_add]
  ring

/-- Central reflection plus a grid shift preserves refined piecewise
linearity. The optional sign on function values can then be applied. -/
theorem piecewiseAffine_reflect (q : ℕ) (u : Point → ℝ)
    (hu : PiecewiseAffine q u) (k l : ℤ) :
    PiecewiseAffine q (fun x => u (-x + ((k : ℝ)/q, (l : ℝ)/q))) := by
  refine ⟨hu.1.comp (continuous_id.neg.add continuous_const), ?_⟩
  intro i j positive
  obtain ⟨a,b,c,h⟩ := hu.2 (k-i) (l-j) (!positive)
  refine ⟨-a,-b,a*((k : ℝ)/q)+b*((l : ℝ)/q)+c, ?_⟩
  intro x hx
  dsimp only
  rw [h _ (triangle_reflect hx)]
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    Prod.fst, Prod.snd]
  ring

lemma piecewiseAffine_smul (q : ℕ) (u : Point → ℝ)
    (hu : PiecewiseAffine q u) (s : ℝ) :
    PiecewiseAffine q (fun x => s * u x) := by
  refine ⟨continuous_const.mul hu.1, ?_⟩
  intro i j positive
  obtain ⟨a,b,c,h⟩ := hu.2 i j positive
  refine ⟨s*a,s*b,s*c, ?_⟩
  intro x hx
  dsimp only
  rw [h x hx]
  ring

/-- A coarse grid displacement is also a refined grid displacement. -/
lemma grid_refine {q m : ℕ} (hm : 0 < m) {x : Point} (hx : OnGrid q x) :
    OnGrid (m*q) x := by
  obtain ⟨i,j,rfl⟩ := hx
  refine ⟨(m : ℤ)*i, (m : ℤ)*j, ?_⟩
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  ext <;> simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  · field_simp
  · field_simp

/-- All signed copies used in reconstruction preserve refined piecewise
linearity. The displacement need only lie on the coarser grid. -/
theorem piecewiseAffine_signed_copy {q m : ℕ} (hm : 0 < m)
    (u : Point → ℝ) (hu : PiecewiseAffine (m*q) u)
    (d : Point) (hd : OnGrid q d) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    PiecewiseAffine (m*q) (fun x => s * u (s • x + d)) := by
  obtain ⟨k,l,hkl⟩ := grid_refine hm hd
  subst d
  rcases hs with hs | hs
  · subst s
    simpa only [one_smul, one_mul] using piecewiseAffine_translate (m*q) u hu k l
  · subst s
    simpa only [neg_one_smul] using
      piecewiseAffine_smul (m*q) _ (piecewiseAffine_reflect (m*q) u hu k l) (-1)

end Equivariant
