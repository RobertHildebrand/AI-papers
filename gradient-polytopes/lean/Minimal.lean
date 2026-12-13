import Main
open Set
namespace Slope
variable {V : Type} [NormedAddCommGroup V] {L : AddSubgroup V} {b : V} {f u : V → ℝ}
structure Laws (L : AddSubgroup V) (b : V) (f : V → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  zero : f 0 = 0
  per : ∀ x z, z ∈ L → f (x+z) = f x
  sub : Subadd f
  symm : ∀ x, f x + f (b-x) = 1

theorem laws (m : MinimalValid L b f) : Laws L b f := by
  obtain ⟨z,s,h⟩ := basics m
  refine ⟨m.1.1,z,?_,s,h⟩
  intro x y hy
  apply le_antisymm
  · simpa using replaceCost m (x+y) [x] (by simpa using L.neg_mem hy)
  · simpa using replaceCost m x [x+y] (by simpa using hy)

theorem Laws.one (h : Laws L b f) : f b = 1 := by simpa [h.zero] using h.symm b
theorem Laws.cap (h : Laws L b f) (x : V) : f x ≤ 1 := by linarith [h.nn (b-x), h.symm x]
theorem Laws.sum (h : Laws L b f) (l : List V) : f l.sum ≤ cost f l := by
  induction l with
  | nil => simp [h.zero]
  | cons x l ih =>
    rw [List.sum_cons,consCost]
    exact (h.sub x _).trans (add_le_add le_rfl ih)
theorem Laws.hit (h : Laws L b f) {x : V} (hx : x-b ∈ L) : f x = 1 := by
  simpa [h.one] using h.per b (x-b) hx
theorem Laws.valid (h : Laws L b f) : Valid L b f :=
  ⟨h.nn,fun l hl => (h.hit hl).symm.le.trans (h.sum l)⟩
theorem Laws.minimal (h : Laws L b f) : MinimalValid L b f := by
  refine ⟨h.valid,?_⟩
  intro v hv le
  funext x
  have p := hv.2 [x,b-x] (by simp)
  simp only [consCost,nilCost] at p
  linarith [le x,le (b-x),h.symm x]

theorem transfer (h : Laws L b f) (k : Laws L b u) (inc : Inherits f u)
    (l : List V) (hl : Tight L b f l) : Tight L b u l := by
  have aux (r : List V) (hr : f r.sum = cost f r) : u r.sum = cost u r := by
    induction r with
    | nil => simp [k.zero]
    | cons x r ih =>
      rw [List.sum_cons,consCost] at hr ⊢
      have e := h.sum r
      have a := h.sub x r.sum
      rw [inc _ _ (by linarith),ih (by linarith)]
  exact ⟨hl.1,(aux l ((h.hit hl.1).trans hl.2.symm)).symm.trans (k.hit hl.1)⟩

theorem preserves (m : MinimalValid L b f) (v : Valid L b u)
    (t : ∀ l, Tight L b f l → Tight L b u l) : Laws L b u ∧ Inherits f u := by
  obtain ⟨_,one,sa,inc⟩ := competitor m v t
  have h := laws m
  have pair (x z : V) (hz : z ∈ L) : u x + u (b-x+z) = 1 := by
    simpa using (t [x,b-x+z] ⟨by simpa [← add_assoc] using hz,by simp [h.per _ _ hz,h.symm]⟩).2
  have symm (x : V) : u x + u (b-x) = 1 := by simpa using pair x 0 L.zero_mem
  refine ⟨⟨v.1,by simpa [one] using symm b,?_,sa,symm⟩,inc⟩
  intro x z hz
  have a := pair (b-x) z hz
  rw [sub_sub_cancel] at a
  linarith [symm x]

theorem scaleAxis (h : Laws L b f) (fac : Facet L b f)
    (nn : ∀ x, 0 ≤ u x) (per : ∀ x z, z ∈ L → u (x+z) = u x)
    (su : Subadd u) (inc : Inherits f u) : ∀ x, u x = u b * f x := by
  have s (x : V) : u b = u x + u (b-x) := by
    simpa using inc x (b-x) (by simp [h.one,h.symm])
  rcases (nn b).eq_or_lt with e|p
  · intro x; rw [← e,zero_mul]; linarith [s x,nn (b-x),nn x]
  let v := fun x => u x / u b
  have l : Laws L b v := by
    refine ⟨fun x => div_nonneg (nn x) p.le,?_,?_,?_,?_⟩
    · have a := s 0
      simp at a
      simp [v,a]
    · intro x z hz; simp [v,per x z hz]
    · intro x y; unfold v; rw [← add_div]; exact div_le_div_of_nonneg_right (su x y) p.le
    · intro x; unfold v; rw [← add_div,← s x, div_self p.ne']
  have i : Inherits f v := fun x y e => by simp [v,inc x y e,add_div]
  have eq := fac.2 v l.valid (transfer h l i)
  intro x
  rw [← eq, mul_comm]
  exact (div_mul_cancel₀ _ p.ne').symm
end Slope
