import Equivariant.TriangleHull

namespace Equivariant

/-- Three distinct square corners become exactly the standard triangle
vertices after reversing a suitable subset of the two coordinates. -/
lemma three_corner_set_normalizes (a b c : SquareCorner)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ missing : SquareCorner,
      cornerFlip missing '' ({a,b,c} : Set SquareCorner)=
        {(false,false),(true,false),(false,true)} := by
  obtain ⟨missing,hm⟩ := three_corners_omit_one a b c hab hac hbc
  refine ⟨missing,?_⟩
  ext d
  constructor
  · rintro ⟨e,he,rfl⟩
    have hn : e ≠ missing := (hm e).mpr he
    exact (cornerFlip_normalizes missing e).mp hn
  · intro hd
    let e := cornerFlip missing d
    have he : cornerFlip missing e=d := cornerFlip_involution missing d
    have hn : e ≠ missing := (cornerFlip_normalizes missing e).mpr (he.symm ▸ hd)
    exact ⟨e,(hm e).mp hn,he⟩

/-- This is the geometric, not just vertex-wise, normalization: the entire
convex hull is sent to the normalized triangle by an invertible affine map. -/
theorem three_corner_hull_normalizes (a b c : SquareCorner)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ missing : SquareCorner,
      squareFlip missing '' convexHull ℝ ({cornerPoint a,cornerPoint b,cornerPoint c} : Set Point)=
        standardTriangle := by
  obtain ⟨missing,hm⟩ := three_corner_set_normalizes a b c hab hac hbc
  refine ⟨missing,?_⟩
  rw [(squareFlip missing).image_convexHull,standardTriangle_hull]
  congr 1
  have he : squareFlip missing '' ({cornerPoint a,cornerPoint b,cornerPoint c} : Set Point)=
      cornerPoint '' (cornerFlip missing '' ({a,b,c} : Set SquareCorner)) := by
    simp only [Set.image_insert_eq,Set.image_singleton,squareFlip_corner]
  rw [he,hm]
  simp [cornerPoint]

/-- An arbitrary nondegenerate triangle whose three vertices are integer
points of the unit square has precisely the normalized triangular domain,
after optional coordinate reversals. -/
theorem integer_square_triangle_normalizes (a b c : Point)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (a.1=0 ∨ a.1=1) ∧ (a.2=0 ∨ a.2=1))
    (hb : (b.1=0 ∨ b.1=1) ∧ (b.2=0 ∨ b.2=1))
    (hc : (c.1=0 ∨ c.1=1) ∧ (c.2=0 ∨ c.2=1)) :
    ∃ missing : SquareCorner,
      squareFlip missing '' convexHull ℝ ({a,b,c} : Set Point)=standardTriangle := by
  obtain ⟨a',rfl⟩ := unit_square_corner a ha
  obtain ⟨b',rfl⟩ := unit_square_corner b hb
  obtain ⟨c',rfl⟩ := unit_square_corner c hc
  exact three_corner_hull_normalizes a' b' c'
    (fun h => hab (congrArg cornerPoint h))
    (fun h => hac (congrArg cornerPoint h))
    (fun h => hbc (congrArg cornerPoint h))

/-- Inverting the normalization identity gives the precise feasible
parameter domain, not just an equality of vertex sets. -/
lemma normalized_domain_iff (F : Point ≃ᵃ[ℝ] Point) (K : Set Point)
    (missing : SquareCorner)
    (hn : squareFlip missing '' (F.symm '' K)=standardTriangle) (x : Point) :
    F (squareFlip missing x) ∈ K ↔ x ∈ standardTriangle := by
  constructor
  · intro hx
    have hi : F.symm (F (squareFlip missing x)) ∈ F.symm '' K :=
      ⟨F (squareFlip missing x),hx,rfl⟩
    have h := Set.mem_image_of_mem (squareFlip missing) hi
    rw [hn] at h
    simpa only [F.symm_apply_apply,squareFlip_involution] using h
  · intro hx
    rw [←hn] at hx
    obtain ⟨y,⟨z,hz,rfl⟩,he⟩ := hx
    have he' := congrArg (squareFlip missing) he
    rw [squareFlip_involution] at he'
    rw [←he',F.apply_symm_apply]
    exact hz

end Equivariant
