import Classification
import Saturation

open Set
namespace JointCuts
noncomputable section

def sevenRow (x y : ℝ) : Fin 6 → ℝ := ![x,y,1/2,1-y,1-x,1]

def sevenProfile (x y : ℝ) (z : ZMod 7) : ℝ :=
  ![0,x,y,1/2,1-y,1-x,1] (⟨z.val,z.val_lt⟩ : Fin 7)

def sevenVertices : Fin 4 → Fin 6 → ℝ :=
  ![sevenRow (1/6) (1/3), sevenRow (2/5) (4/5),
    sevenRow (3/4) (1/3), sevenRow (3/4) (5/8)]

/-- Exact reduced halfspace representation in coordinates 1 and 2. -/
def sevenBounds (x y : ℝ) : Prop :=
  y ≤ 2*x ∧ 1/3 ≤ y ∧ x ≤ 3/4 ∧ x + 2*y ≤ 2

set_option maxHeartbeats 1000000 in
theorem seven_feasible {x y : ℝ} (h : sevenBounds x y) :
    sevenRow x y ∈ groupCuts (6 : ZMod (6+1)) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  have all (z : ZMod 7) : ∃ i : Fin 7, z = (i.val : ZMod 7) :=
    ⟨⟨z.val,z.val_lt⟩,(ZMod.natCast_zmod_val z).symm⟩
  refine ⟨sevenProfile x y, ⟨⟨⟨rfl,?_⟩,?_⟩,?_⟩,?_⟩
  · intro z
    obtain ⟨i,rfl⟩ := all z
    fin_cases i
    · change 0 ≤ (0:ℝ); linarith
    · change 0 ≤ x; linarith
    · change 0 ≤ y; linarith
    · change 0 ≤ (1/2 : ℝ); linarith
    · change 0 ≤ (1-y); linarith
    · change 0 ≤ (1-x); linarith
    · change 0 ≤ (1:ℝ); linarith
  · intro z w
    obtain ⟨i,rfl⟩ := all z
    obtain ⟨j,rfl⟩ := all w
    fin_cases i <;> fin_cases j
    · change (0:ℝ) ≤ (0:ℝ) + (0:ℝ); linarith
    · change x ≤ (0:ℝ) + x; linarith
    · change y ≤ (0:ℝ) + y; linarith
    · change (1/2 : ℝ) ≤ (0:ℝ) + (1/2 : ℝ); linarith
    · change (1-y) ≤ (0:ℝ) + (1-y); linarith
    · change (1-x) ≤ (0:ℝ) + (1-x); linarith
    · change (1:ℝ) ≤ (0:ℝ) + (1:ℝ); linarith
    · change x ≤ x + (0:ℝ); linarith
    · change y ≤ x + x; linarith
    · change (1/2 : ℝ) ≤ x + y; linarith
    · change (1-y) ≤ x + (1/2 : ℝ); linarith
    · change (1-x) ≤ x + (1-y); linarith
    · change (1:ℝ) ≤ x + (1-x); linarith
    · change (0:ℝ) ≤ x + (1:ℝ); linarith
    · change y ≤ y + (0:ℝ); linarith
    · change (1/2 : ℝ) ≤ y + x; linarith
    · change (1-y) ≤ y + y; linarith
    · change (1-x) ≤ y + (1/2 : ℝ); linarith
    · change (1:ℝ) ≤ y + (1-y); linarith
    · change (0:ℝ) ≤ y + (1-x); linarith
    · change x ≤ y + (1:ℝ); linarith
    · change (1/2 : ℝ) ≤ (1/2 : ℝ) + (0:ℝ); linarith
    · change (1-y) ≤ (1/2 : ℝ) + x; linarith
    · change (1-x) ≤ (1/2 : ℝ) + y; linarith
    · change (1:ℝ) ≤ (1/2 : ℝ) + (1/2 : ℝ); linarith
    · change (0:ℝ) ≤ (1/2 : ℝ) + (1-y); linarith
    · change x ≤ (1/2 : ℝ) + (1-x); linarith
    · change y ≤ (1/2 : ℝ) + (1:ℝ); linarith
    · change (1-y) ≤ (1-y) + (0:ℝ); linarith
    · change (1-x) ≤ (1-y) + x; linarith
    · change (1:ℝ) ≤ (1-y) + y; linarith
    · change (0:ℝ) ≤ (1-y) + (1/2 : ℝ); linarith
    · change x ≤ (1-y) + (1-y); linarith
    · change y ≤ (1-y) + (1-x); linarith
    · change (1/2 : ℝ) ≤ (1-y) + (1:ℝ); linarith
    · change (1-x) ≤ (1-x) + (0:ℝ); linarith
    · change (1:ℝ) ≤ (1-x) + x; linarith
    · change (0:ℝ) ≤ (1-x) + y; linarith
    · change x ≤ (1-x) + (1/2 : ℝ); linarith
    · change y ≤ (1-x) + (1-y); linarith
    · change (1/2 : ℝ) ≤ (1-x) + (1-x); linarith
    · change (1-y) ≤ (1-x) + (1:ℝ); linarith
    · change (1:ℝ) ≤ (1:ℝ) + (0:ℝ); linarith
    · change (0:ℝ) ≤ (1:ℝ) + x; linarith
    · change x ≤ (1:ℝ) + y; linarith
    · change y ≤ (1:ℝ) + (1/2 : ℝ); linarith
    · change (1/2 : ℝ) ≤ (1:ℝ) + (1-y); linarith
    · change (1-y) ≤ (1:ℝ) + (1-x); linarith
    · change (1-x) ≤ (1:ℝ) + (1:ℝ); linarith
  · intro z
    obtain ⟨i,rfl⟩ := all z
    fin_cases i
    · change (0:ℝ) + (1:ℝ) = 1; linarith
    · change x + (1-x) = 1; linarith
    · change y + (1-y) = 1; linarith
    · change (1/2 : ℝ) + (1/2 : ℝ) = 1; linarith
    · change (1-y) + y = 1; linarith
    · change (1-x) + x = 1; linarith
    · change (1:ℝ) + (0:ℝ) = 1; linarith
  · funext i
    fin_cases i <;> rfl

theorem seven_complete {a : Fin 6 → ℝ} (ha : a ∈ groupCuts (6 : ZMod (6+1))) :
    sevenBounds (a 0) (a 1) ∧ a = sevenRow (a 0) (a 1) := by
  obtain ⟨p,hp,rfl⟩ := ha
  have hz : p 0 = 0 := hp.1.1.1
  have h6 : p 0 + p 6 = 1 := hp.2 0
  have h15 : p 1 + p 5 = 1 := hp.2 1
  have h24 : p 2 + p 4 = 1 := hp.2 2
  have h33 : p 3 + p 3 = 1 := hp.2 3
  have h11 : p 2 ≤ p 1 + p 1 := hp.1.2 1 1
  have h22 : p 4 ≤ p 2 + p 2 := hp.1.2 2 2
  have h55 : p 3 ≤ p 5 + p 5 := hp.1.2 5 5
  have h44 : p 1 ≤ p 4 + p 4 := hp.1.2 4 4
  change sevenBounds (p 1) (p 2) ∧ _ = sevenRow (p 1) (p 2)
  refine ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,?_⟩
  funext i
  fin_cases i
  · rfl
  · rfl
  · change p 3 = 1/2; linarith
  · change p 4 = 1-p 2; linarith
  · change p 5 = 1-p 1; linarith
  · change p 6 = 1; linarith

theorem seven_vertices_feasible (i : Fin 4) :
    sevenVertices i ∈ groupCuts (6 : ZMod (6+1)) := by
  fin_cases i
  · exact seven_feasible (x := 1/6) (y := 1/3) (by norm_num [sevenBounds])
  · exact seven_feasible (x := 2/5) (y := 4/5) (by norm_num [sevenBounds])
  · exact seven_feasible (x := 3/4) (y := 1/3) (by norm_num [sevenBounds])
  · exact seven_feasible (x := 3/4) (y := 5/8) (by norm_num [sevenBounds])

theorem seven_hull : groupCuts (6 : ZMod (6+1)) ⊆ convexHull ℝ (range sevenVertices) := by
  intro a ha
  obtain ⟨h,he⟩ := seven_complete ha
  rw [he]
  generalize a 0 = x, a 1 = y at h ⊢
  obtain ⟨h1,h2,h3,h4⟩ := h
  have combo (w : Fin 4 → ℝ) (hn : ∀ i, 0 ≤ w i) (hs : w 0+w 1+w 2+w 3=1)
      (hx : w 0*(1/6)+w 1*(2/5)+w 2*(3/4)+w 3*(3/4)=x)
      (hy : w 0*(1/3)+w 1*(4/5)+w 2*(1/3)+w 3*(5/8)=y) :
      sevenRow x y ∈ convexHull ℝ (range sevenVertices) := by
    have hsum : ∑ i, w i = 1 := by rw [Fin.sum_univ_four]; exact hs
    have hm := (convex_convexHull ℝ (range sevenVertices)).sum_mem
      (fun i _ => hn i) hsum (fun i _ => subset_convexHull ℝ (range sevenVertices) (mem_range_self i))
    rw [Fin.sum_univ_four] at hm
    have heq : w 0 • sevenVertices 0 + w 1 • sevenVertices 1 + w 2 • sevenVertices 2 +
        w 3 • sevenVertices 3 = sevenRow x y := by
      funext i
      fin_cases i
      · change w 0*(1/6) + w 1*(2/5) + w 2*(3/4) + w 3*(3/4) = x; linarith
      · change w 0*(1/3) + w 1*(4/5) + w 2*(1/3) + w 3*(5/8) = y; linarith
      · change w 0*(1/2) + w 1*(1/2) + w 2*(1/2) + w 3*(1/2) = 1/2; linarith
      · change w 0*(1-(1/3)) + w 1*(1-(4/5)) + w 2*(1-(1/3)) + w 3*(1-(5/8)) = 1-(y); linarith
      · change w 0*(1-(1/6)) + w 1*(1-(2/5)) + w 2*(1-(3/4)) + w 3*(1-(3/4)) = 1-(x); linarith
      · change w 0*(1) + w 1*(1) + w 2*(1) + w 3*(1) = 1; linarith
    rwa [heq] at hm
  rcases le_total (2*x+1) (4*y) with hu|hl
  · apply combo ![6*(2-x-2*y)/7,5*(4*y-2*x-1)/7,0,8*(2*x-y)/7]
    · intro i; fin_cases i
      · change (0 : ℝ) ≤ 6*(2-x-2*y)/7; linarith
      · change (0 : ℝ) ≤ 5*(4*y-2*x-1)/7; linarith
      · change (0 : ℝ) ≤ 0; linarith
      · change (0 : ℝ) ≤ 8*(2*x-y)/7; linarith
    · change (6*(2-x-2*y)/7) + (5*(4*y-2*x-1)/7) + (0) + (8*(2*x-y)/7) = 1; ring
    · change (6*(2-x-2*y)/7)*(1/6) + (5*(4*y-2*x-1)/7)*(2/5) + (0)*(3/4) + (8*(2*x-y)/7)*(3/4) = x; ring
    · change (6*(2-x-2*y)/7)*(1/3) + (5*(4*y-2*x-1)/7)*(4/5) + (0)*(1/3) + (8*(2*x-y)/7)*(5/8) = y; ring
  · apply combo ![12*(3/4-x)/7,0,12*(2*x+1-4*y)/14,24*(y-1/3)/7]
    · intro i; fin_cases i
      · change (0 : ℝ) ≤ 12*(3/4-x)/7; linarith
      · change (0 : ℝ) ≤ 0; linarith
      · change (0 : ℝ) ≤ 12*(2*x+1-4*y)/14; linarith
      · change (0 : ℝ) ≤ 24*(y-1/3)/7; linarith
    · change (12*(3/4-x)/7) + (0) + (12*(2*x+1-4*y)/14) + (24*(y-1/3)/7) = 1; ring
    · change (12*(3/4-x)/7)*(1/6) + (0)*(2/5) + (12*(2*x+1-4*y)/14)*(3/4) + (24*(y-1/3)/7)*(3/4) = x; ring
    · change (12*(3/4-x)/7)*(1/3) + (0)*(4/5) + (12*(2*x+1-4*y)/14)*(1/3) + (24*(y-1/3)/7)*(5/8) = y; ring

/-- An exposed minimum in the first two coordinates suffices. -/
theorem seven_exposed (v : Fin 6 → ℝ) (hv : v ∈ groupCuts (6 : ZMod (6+1)))
    (r s : ℝ) (h : ∀ x y, sevenBounds x y →
      r*x+s*y ≤ r*v 0+s*v 1 → x=v 0 ∧ y=v 1) :
    v ∈ extremePoints ℝ (groupCuts (6 : ZMod (6+1))) := by
  let f := fun a : Fin 6 → ℝ => r*a 0+s*a 1
  have lower (a) (ha : a ∈ groupCuts (6 : ZMod (6+1))) : f v ≤ f a := by
    by_contra! hl
    obtain ⟨e,g⟩ := h _ _ (seven_complete ha).1 hl.le
    exact hl.ne (by unfold f; rw [e,g])
  refine ⟨hv,?_⟩
  rintro a ha b hb ⟨u,w,hu,hw,hs,he⟩
  have eq : u*f a+w*f b=f v := by
    rw [← he]
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have le : f a ≤ f v := by
    apply le_of_mul_le_mul_left _ hu
    linarith [mul_le_mul_of_nonneg_left (lower b hb) hw.le,
      congrArg (fun t : ℝ => t * f v) hs]
  obtain ⟨e,g⟩ := h _ _ (seven_complete ha).1 le
  exact (seven_complete ha).2.trans (by rw [e,g]; exact (seven_complete hv).2.symm)

theorem seven_extreme (i : Fin 4) :
    sevenVertices i ∈ extremePoints ℝ (groupCuts (6 : ZMod (6+1))) := by
  have hf := seven_vertices_feasible i
  fin_cases i
  · apply seven_exposed _ hf (1) (0)
    intro x y h
    obtain ⟨h1,h2,h3,h4⟩ := h
    change (1)*x+(0)*y ≤ (1)*(1/6)+(0)*(1/3) → x=1/6 ∧ y=1/3
    intro he; constructor <;> linarith
  · apply seven_exposed _ hf (0) (-1)
    intro x y h
    obtain ⟨h1,h2,h3,h4⟩ := h
    change (0)*x+(-1)*y ≤ (0)*(2/5)+(-1)*(4/5) → x=2/5 ∧ y=4/5
    intro he; constructor <;> linarith
  · apply seven_exposed _ hf (-1) (1)
    intro x y h
    obtain ⟨h1,h2,h3,h4⟩ := h
    change (-1)*x+(1)*y ≤ (-1)*(3/4)+(1)*(1/3) → x=3/4 ∧ y=1/3
    intro he; constructor <;> linarith
  · apply seven_exposed _ hf (-1) (-1)
    intro x y h
    obtain ⟨h1,h2,h3,h4⟩ := h
    change (-1)*x+(-1)*y ≤ (-1)*(3/4)+(-1)*(5/8) → x=3/4 ∧ y=5/8
    intro he; constructor <;> linarith

theorem seven_vertex_set :
    extremePoints ℝ (groupCuts (6 : ZMod (6+1))) = range sevenVertices := by
  have eq : groupCuts (6 : ZMod (6+1)) = convexHull ℝ (range sevenVertices) := by
    refine seven_hull.antisymm (convexHull_min ?_ (groupCuts_convex _))
    rintro _ ⟨i,rfl⟩
    exact seven_vertices_feasible i
  apply Set.Subset.antisymm
  · rw [eq]; exact extremePoints_convexHull_subset
  · rintro _ ⟨i,rfl⟩; exact seven_extreme i

/-- For every budget, equality with the full four-cut score is equivalent
to including all four rows. At budget four this forces a permutation. -/
theorem seven_optimal_iff {k : ℕ} (A : Fin k → Fin 6 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A ≤ unionScore sevenVertices ∧
    (unionScore A = unionScore sevenVertices ↔ range sevenVertices ⊆ range A) := by
  let _ : Fact (6+1).Prime := ⟨by decide⟩
  have h := saturated_optimum (b := (6 : ZMod (6+1))) (by decide) sevenVertices
    seven_vertices_feasible seven_vertex_set.le A ha
  rwa [seven_vertex_set] at h

theorem seven_unique_quadruple (A : Fin 4 → Fin 6 → ℝ)
    (ha : ∀ i, A i ∈ groupCuts (6 : ZMod (6+1))) :
    unionScore A = unionScore sevenVertices ↔
      ∃ σ : Equiv.Perm (Fin 4), A = sevenVertices ∘ σ := by
  constructor
  · intro he
    have h := (seven_optimal_iff A ha).2.mp he
    choose f hf using (fun i => show ∃ j, A j = sevenVertices i from h (mem_range_self i))
    have inj : Function.Injective sevenVertices := by
      intro i j hij
      have h0 := congrFun hij 0
      have h1 := congrFun hij 1
      fin_cases i <;> fin_cases j
      · rfl
      · change (1/6 : ℝ) = 2/5 at h0; norm_num at h0
      · change (1/6 : ℝ) = 3/4 at h0; norm_num at h0
      · change (1/6 : ℝ) = 3/4 at h0; norm_num at h0
      · change (2/5 : ℝ) = 1/6 at h0; norm_num at h0
      · rfl
      · change (2/5 : ℝ) = 3/4 at h0; norm_num at h0
      · change (2/5 : ℝ) = 3/4 at h0; norm_num at h0
      · change (3/4 : ℝ) = 1/6 at h0; norm_num at h0
      · change (3/4 : ℝ) = 2/5 at h0; norm_num at h0
      · rfl
      · change (1/3 : ℝ) = 5/8 at h1; norm_num at h1
      · change (3/4 : ℝ) = 1/6 at h0; norm_num at h0
      · change (3/4 : ℝ) = 2/5 at h0; norm_num at h0
      · change (5/8 : ℝ) = 1/3 at h1; norm_num at h1
      · rfl
    have fi : Function.Injective f := fun i j hij =>
      inj ((hf i).symm.trans ((congrArg A hij).trans (hf j)))
    let e := Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩
    refine ⟨e.symm, ?_⟩
    funext i
    exact (congrArg A (e.apply_symm_apply i)).symm.trans (hf (e.symm i))
  · rintro ⟨σ,rfl⟩
    exact unionScore_perm _ _

end
end JointCuts
