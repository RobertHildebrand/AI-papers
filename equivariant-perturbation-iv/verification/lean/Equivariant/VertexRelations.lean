import Equivariant.SignedMove

namespace Equivariant

/-- Validity in the two nonsingleton arguments identifies the target with
the translated source when the first argument is a vertex. -/
theorem vertex_first_image (p : Point) (J K : Set Point)
    (hy : ∀ y ∈ J, ∃ x ∈ ({p} : Set Point), x+y ∈ K)
    (hz : ∀ z ∈ K, ∃ x ∈ ({p} : Set Point), ∃ y ∈ J, x+y=z) :
    (fun y => p+y) '' J=K := by
  ext z
  constructor
  · rintro ⟨y,hyJ,rfl⟩
    obtain ⟨x,hx,h⟩ := hy y hyJ
    simpa only [Set.mem_singleton_iff.mp hx] using h
  · intro hzK
    obtain ⟨x,hx,y,hyJ,he⟩ := hz z hzK
    rw [Set.mem_singleton_iff.mp hx] at he
    exact ⟨y,hyJ,he⟩

/-- A vertex in the sum argument pairs the other faces by central reflection. -/
theorem vertex_sum_image (p : Point) (I J : Set Point)
    (hx : ∀ x ∈ I, ∃ y ∈ J, x+y ∈ ({p} : Set Point))
    (hy : ∀ y ∈ J, ∃ x ∈ I, x+y ∈ ({p} : Set Point)) :
    (fun x => p-x) '' I=J := by
  ext y
  constructor
  · rintro ⟨x,hxI,rfl⟩
    obtain ⟨z,hz,h⟩ := hx x hxI
    have he : x+z=p := Set.mem_singleton_iff.mp h
    have hzEq : p-x=z := by rw [←he]; module
    change p-x ∈ J
    rwa [hzEq]
  · intro hyJ
    obtain ⟨x,hxI,h⟩ := hy y hyJ
    have he : x+y=p := Set.mem_singleton_iff.mp h
    refine ⟨x,hxI,?_⟩
    rw [←he]
    module

/-- Once the image identity is known, a vertex-first functional relation
is exactly a translation identification of the two face functions. -/
theorem vertex_first_equation_iff (p : Point) (J K : Set Point)
    (hmap : (fun y => p+y) '' J=K) (u : Point → ℝ) (hzero : u p=0) :
    (∀ x ∈ ({p} : Set Point), ∀ y ∈ J, x+y ∈ K → u x+u y=u (x+y)) ↔
    (∀ y ∈ J, u (p+y)=u y) := by
  constructor
  · intro h y hy
    have hmem : p+y ∈ K := by rw [←hmap]; exact ⟨y,hy,rfl⟩
    have he := h p (Set.mem_singleton p) y hy hmem
    simpa only [hzero,zero_add] using he.symm
  · intro h x hx y hy _
    rw [Set.mem_singleton_iff.mp hx,hzero,zero_add,h y hy]

/-- A vertex-sum functional relation is exactly a negative reflection
identification. The same minus sign occurs in space and in function values. -/
theorem vertex_sum_equation_iff (p : Point) (I J : Set Point)
    (hmap : (fun x => p-x) '' I=J) (u : Point → ℝ) (hzero : u p=0) :
    (∀ x ∈ I, ∀ y ∈ J, x+y=p → u x+u y=u p) ↔
    (∀ x ∈ I, u (p-x)= -u x) := by
  constructor
  · intro h x hx
    have hmem : p-x ∈ J := by rw [←hmap]; exact ⟨x,hx,rfl⟩
    have he := h x hx (p-x) hmem (by module)
    linarith
  · intro h x hx y hy he
    have hyEq : y=p-x := by rw [←he]; module
    rw [hyEq,h x hx,hzero]
    ring

end Equivariant
