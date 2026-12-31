import Equivariant.Geometry

namespace Equivariant

lemma triangle_positive_iff (q : ℕ) (hq : 0 < q) (i j : ℤ) (x : Point) :
    x ∈ triangle q i j true ↔
    (i : ℝ) ≤ q*x.1 ∧ (j : ℝ) ≤ q*x.2 ∧ q*(x.1+x.2) ≤ i+j+1 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  constructor
  · rintro ⟨y,hy,he⟩
    have he1 : (q : ℝ)*x.1 = i+y.1 := by rw [← he]; dsimp; field_simp
    have he2 : (q : ℝ)*x.2 = j+y.2 := by rw [← he]; dsimp; field_simp
    exact ⟨by linarith [hy.1], by linarith [hy.2.1], by nlinarith [hy.2.2]⟩
  · intro hx
    refine ⟨((q:ℝ)*x.1-i, (q:ℝ)*x.2-j), ?_, ?_⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2.1], by nlinarith [hx.2.2]⟩
    · ext <;> dsimp <;> field_simp <;> ring

lemma triangle_negative_iff (q : ℕ) (hq : 0 < q) (i j : ℤ) (x : Point) :
    x ∈ triangle q i j false ↔
    q*x.1 ≤ (i : ℝ) ∧ q*x.2 ≤ (j : ℝ) ∧ i+j-1 ≤ q*(x.1+x.2) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  constructor
  · rintro ⟨y,hy,he⟩
    have he1 : (q : ℝ)*x.1 = i-y.1 := by rw [← he]; dsimp; field_simp; ring
    have he2 : (q : ℝ)*x.2 = j-y.2 := by rw [← he]; dsimp; field_simp; ring
    exact ⟨by linarith [hy.1], by linarith [hy.2.1], by nlinarith [hy.2.2]⟩
  · intro hx
    refine ⟨((i:ℝ)-q*x.1, (j:ℝ)-q*x.2), ?_, ?_⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2.1], by nlinarith [hx.2.2]⟩
    · ext <;> dsimp <;> field_simp <;> ring

lemma triangle_index_bounds (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    (x : Point) (hx : x ∈ triangle q i j b) :
    (i:ℝ)-1 ≤ q*x.1 ∧ q*x.1 ≤ i+1 ∧ (j:ℝ)-1 ≤ q*x.2 ∧ q*x.2 ≤ j+1 := by
  cases b
  · rw [triangle_negative_iff q hq] at hx
    rcases hx with ⟨h1,h2,h3⟩
    exact ⟨by nlinarith, by linarith, by nlinarith, by linarith⟩
  · rw [triangle_positive_iff q hq] at hx
    rcases hx with ⟨h1,h2,h3⟩
    exact ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩

lemma triangle_closed (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) :
    IsClosed (triangle q i j b) := by
  cases b
  · have he : triangle q i j false = {x : Point |
        (q:ℝ)*x.1 ≤ i ∧ (q:ℝ)*x.2 ≤ j ∧ (i:ℝ)+j-1 ≤ q*(x.1+x.2)} := by
      ext x; exact triangle_negative_iff q hq i j x
    rw [he]
    exact (isClosed_le (continuous_const.mul continuous_fst) continuous_const).inter
      ((isClosed_le (continuous_const.mul continuous_snd) continuous_const).inter
        (isClosed_le continuous_const (continuous_const.mul (continuous_fst.add continuous_snd))))
  · have he : triangle q i j true = {x : Point |
        (i:ℝ) ≤ q*x.1 ∧ (j:ℝ) ≤ q*x.2 ∧ (q:ℝ)*(x.1+x.2) ≤ i+j+1} := by
      ext x; exact triangle_positive_iff q hq i j x
    rw [he]
    exact (isClosed_le continuous_const (continuous_const.mul continuous_fst)).inter
      ((isClosed_le continuous_const (continuous_const.mul continuous_snd)).inter
        (isClosed_le (continuous_const.mul (continuous_fst.add continuous_snd)) continuous_const))

/-- Every point lies in one of the two triangles of its grid square. -/
theorem triangle_cover (q : ℕ) (hq : 0 < q) (x : Point) :
    ∃ (i j : ℤ) (b : Bool), x ∈ triangle q i j b := by
  let i : ℤ := ⌊(q:ℝ)*x.1⌋
  let j : ℤ := ⌊(q:ℝ)*x.2⌋
  have hi : (i:ℝ) ≤ q*x.1 := Int.floor_le _
  have hj : (j:ℝ) ≤ q*x.2 := Int.floor_le _
  have hi' : (q:ℝ)*x.1 < i+1 := Int.lt_floor_add_one _
  have hj' : (q:ℝ)*x.2 < j+1 := Int.lt_floor_add_one _
  by_cases h : (q:ℝ)*(x.1+x.2) ≤ i+j+1
  · exact ⟨i,j,true,(triangle_positive_iff q hq i j x).mpr ⟨hi,hj,h⟩⟩
  · refine ⟨i+1,j+1,false,(triangle_negative_iff q hq (i+1) (j+1) x).mpr ?_⟩
    simp only [Int.cast_add, Int.cast_one]
    exact ⟨by linarith, by linarith, by linarith⟩

abbrev TriangleIndex := (ℤ × ℤ) × Bool

def indexedTriangle (q : ℕ) (n : TriangleIndex) : Set Point :=
  triangle q n.1.1 n.1.2 n.2

/-- The standard triangulation is locally finite. Explicit coordinate
bounds keep all cells meeting a neighborhood in a finite integer box. -/
theorem triangle_locallyFinite (q : ℕ) (hq : 0 < q) : LocallyFinite (indexedTriangle q) := by
  intro x
  let U : Set Point := Set.Ioo (x.1-1) (x.1+1) ×ˢ Set.Ioo (x.2-1) (x.2+1)
  have hU : U ∈ nhds x := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    (by constructor <;> constructor <;> linarith)
  let a : ℤ := ⌊(q:ℝ)*x.1⌋
  let b : ℤ := ⌊(q:ℝ)*x.2⌋
  let lo : ℤ × ℤ := (a-q-2,b-q-2)
  let hi : ℤ × ℤ := (a+q+2,b+q+2)
  refine ⟨U,hU,?_⟩
  apply ((Set.finite_Icc lo hi).prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
  intro n hn
  obtain ⟨y,hy,hyU⟩ := hn
  have hbnd := triangle_index_bounds q hq n.1.1 n.1.2 n.2 y hy
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have ha : (a:ℝ) ≤ q*x.1 := Int.floor_le _
  have ha' : (q:ℝ)*x.1 < a+1 := Int.lt_floor_add_one _
  have hb : (b:ℝ) ≤ q*x.2 := Int.floor_le _
  have hb' : (q:ℝ)*x.2 < b+1 := Int.lt_floor_add_one _
  have hn1 : a-(q:ℤ)-2 ≤ n.1.1 := by
    apply_mod_cast (show (a:ℝ)-(q:ℝ)-2 ≤ (n.1.1:ℝ) by
      nlinarith [hyU.1.1, hbnd.2.1])
  have hn2 : n.1.1 ≤ a+(q:ℤ)+2 := by
    apply_mod_cast (show (n.1.1:ℝ) ≤ (a:ℝ)+(q:ℝ)+2 by
      nlinarith [hyU.1.2, hbnd.1])
  have hn3 : b-(q:ℤ)-2 ≤ n.1.2 := by
    apply_mod_cast (show (b:ℝ)-(q:ℝ)-2 ≤ (n.1.2:ℝ) by
      nlinarith [hyU.2.1, hbnd.2.2.2])
  have hn4 : n.1.2 ≤ b+(q:ℤ)+2 := by
    apply_mod_cast (show (n.1.2:ℝ) ≤ (b:ℝ)+(q:ℝ)+2 by
      nlinarith [hyU.2.2, hbnd.2.2.1])
  exact ⟨⟨⟨hn1,hn3⟩,⟨hn2,hn4⟩⟩,Set.mem_univ _⟩

end Equivariant
