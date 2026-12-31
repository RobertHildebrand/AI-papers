import Equivariant.TransverseCoordinates
import Equivariant.RefinedReconstruction

namespace Equivariant

noncomputable def triangleCoordinates (q : ℕ) (i j : ℤ) (b : Bool) (x : Point) : Point :=
  (orientationSign b*((q:ℝ)*x.1-i),orientationSign b*((q:ℝ)*x.2-j))

lemma triangleCoordinates_point (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) (x : Point) :
    triangleCoordinates q i j b (trianglePoint q i j b x)=x := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases b <;> ext <;> simp [triangleCoordinates,trianglePoint,orientationSign] <;> field_simp <;> ring

lemma trianglePoint_coordinates (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool) (x : Point) :
    trianglePoint q i j b (triangleCoordinates q i j b x)=x := by
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases b <;> ext <;> simp [triangleCoordinates,trianglePoint,orientationSign] <;> field_simp <;> ring

lemma triangleCoordinates_mem (q : ℕ) (hq : 0 < q) (i j : ℤ) (b : Bool)
    {x : Point} (hx : x ∈ triangle q i j b) : triangleCoordinates q i j b x ∈ standardTriangle := by
  obtain ⟨y,hy,rfl⟩ := hx
  change triangleCoordinates q i j b (trianglePoint q i j b y) ∈ _
  rwa [triangleCoordinates_point q hq]

def localFineIndex (m : ℕ) (i a : ℤ) (b : Bool) : ℤ :=
  if b then a-(m:ℤ)*i else (m:ℤ)*i-a

def localFineOrientation (b c : Bool) : Bool := if b then c else !c

lemma triangleCoordinates_fine_point (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (i j a d : ℤ) (b c : Bool) (x : Point) :
    triangleCoordinates q i j b (trianglePoint (m*q) a d c x)=
      trianglePoint m (localFineIndex m i a b) (localFineIndex m j d b)
        (localFineOrientation b c) x := by
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  cases b <;> cases c <;> ext <;>
    simp [triangleCoordinates,trianglePoint,orientationSign,localFineIndex,localFineOrientation,
      Nat.cast_mul,Int.cast_mul,Int.cast_sub] <;> field_simp <;> ring

/-- The local coordinate chart carries each actual refined triangle onto
an actual triangle of the normalized mesh, including reflected cells. -/
theorem triangleCoordinates_fine_image (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (i j a d : ℤ) (b c : Bool) :
    triangleCoordinates q i j b '' triangle (m*q) a d c =
      triangle m (localFineIndex m i a b) (localFineIndex m j d b) (localFineOrientation b c) := by
  ext x
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,(triangleCoordinates_fine_point m q hm hq i j a d b c z).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨trianglePoint (m*q) a d c z,trianglePoint_mem _ _ _ _ _ hz,
      triangleCoordinates_fine_point m q hm hq i j a d b c z⟩

/-- Normalized local reconstruction transfers to the refined mesh on any
coarse triangle. This is local: no extension outside that triangle is assumed. -/
theorem piecewiseAffineOn_triangleCoordinates (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    (i j : ℤ) (b : Bool) (u : Point → ℝ)
    (hu : PiecewiseAffineOn m standardTriangle u) :
    PiecewiseAffineOn (m*q) (triangle q i j b) (u ∘ triangleCoordinates q i j b) := by
  refine ⟨hu.1.comp (by unfold triangleCoordinates; fun_prop)
    (fun _ hx => triangleCoordinates_mem q hq i j b hx),?_⟩
  intro a d c hsub
  have he := triangleCoordinates_fine_image m q hm hq i j a d b c
  have hsub' : triangle m (localFineIndex m i a b) (localFineIndex m j d b)
      (localFineOrientation b c) ⊆ standardTriangle := by
    rw [←he]
    rintro x ⟨y,hy,rfl⟩
    exact triangleCoordinates_mem q hq i j b (hsub hy)
  obtain ⟨A,B,C,hABC⟩ := hu.2 _ _ _ hsub'
  refine ⟨A*orientationSign b*q,B*orientationSign b*q,
    C-A*orientationSign b*i-B*orientationSign b*j,?_⟩
  intro x hx
  have hx' : triangleCoordinates q i j b x ∈ triangle m (localFineIndex m i a b)
      (localFineIndex m j d b) (localFineOrientation b c) := by
    rw [←he]
    exact ⟨x,hx,rfl⟩
  change u (triangleCoordinates q i j b x)=_
  rw [hABC _ hx']
  dsimp [triangleCoordinates]
  ring

end Equivariant
