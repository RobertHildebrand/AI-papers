import Geometry
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {J : Type} [Fintype J]

def outer (A : Finset (J → ℝ)) :=
  A.filter (fun x => x ∈ (convexHull ℝ (A : Set (J → ℝ))).extremePoints ℝ)

theorem outer_spec {A : Finset (J → ℝ)} {x} (hx : x ∈ A) :
    x ∈ outer A ↔ ∃ a, ∀ y ∈ A, x ≠ y → form a y < form a x := by
  rw [outer,mem_filter,and_iff_right hx,vertex_iff A.finite_toSet hx]
  rfl

theorem max_vertex (A : Finset (J → ℝ)) (hne : A.Nonempty) (a : J → ℝ) :
    ∃ x ∈ outer A, ∀ y ∈ A, form a y ≤ form a x := by
  let P := convexHull ℝ (A : Set (J → ℝ))
  have hc : IsCompact P := A.finite_toSet.isCompact_convexHull
  let f := (form a).toContinuousLinearMap
  have hn : P.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,subset_convexHull ℝ _ hx⟩
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn hn f.continuous.continuousOn
  have ex : IsExposed ℝ P {z ∈ P | ∀ w ∈ P, f w ≤ f z} := fun _ => ⟨f,rfl⟩
  obtain ⟨z,hz⟩ := (hc.of_isClosed_subset (ex.isClosed hc.isClosed) ex.isExtreme.1).extremePoints_nonempty
    ⟨x,hx,fun _ hw => hm hw⟩
  have h := ex.isExtreme.extremePoints_subset_extremePoints hz
  have hzA : z ∈ A := extremePoints_convexHull_subset h
  exact ⟨z,mem_filter.mpr ⟨hzA,h⟩,fun y hy =>
    (extremePoints_subset hz).2 y (subset_convexHull ℝ _ hy)⟩

def rest (A : Finset (J → ℝ)) := A \ outer A

inductive Rounds : Finset (J → ℝ) → ℕ → Prop where
  | empty : Rounds ∅ 0
  | step {A n} (h : A.Nonempty) (hr : Rounds (rest A) n) : Rounds A (n+1)

theorem rounds_exist (A : Finset (J → ℝ)) : ∃ n, Rounds A n := by
  by_cases hn : A.Nonempty
  · obtain ⟨x,hx,_⟩ := max_vertex A hn 0
    have hs : (rest A).card < A.card :=
      card_lt_card ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (mem_filter.mp hx).1)).2 hx⟩
    obtain ⟨n,hr⟩ := rounds_exist (rest A)
    exact ⟨_,Rounds.step hn hr⟩
  · rw [not_nonempty_iff_eq_empty.mp hn]; exact ⟨_,Rounds.empty⟩
termination_by A.card

def sums (A B : Finset (J → ℝ)) := (A ×ˢ B).image (fun p => p.1 + p.2)

theorem sumset {A : Finset (J → ℝ)} {n} (hr : Rounds A n)
    (B : Finset (J → ℝ)) (hb : B ⊆ outer B) :
    n * B.card ≤ (sums A B).card := by
  induction hr with
  | empty => simp
  | @step A n hn _ ih =>
    have ex (b : ↥B) := (outer_spec b.property).mp (hb b.property)
    choose a ha using ex
    choose x hx hm using fun b => max_vertex A hn (a b)
    let f := fun b : ↥B => x b + b.val
    have win (b : ↥B) (y c : J → ℝ) (hy : y ∈ A) (hc : c ∈ B) (h : f b = y+c) :
        b.val = c ∧ x b = y := by
      have hbc : b.val = c := by
        by_contra hne
        have he := congrArg (form (a b)) h
        simp only [f,map_add] at he
        linarith [hm b y hy,ha b c hc hne]
      subst c; exact ⟨rfl,add_right_cancel h⟩
    have hi : Function.Injective f := by
      intro b c h
      exact Subtype.ext (win b (x c) c.val (mem_filter.mp (hx c)).1 c.property h).1
    have sub : univ.image f ⊆ sums A B \ sums (rest A) B := by
      intro v hv
      obtain ⟨b,_,rfl⟩ := mem_image.mp hv
      refine mem_sdiff.mpr ⟨mem_image.mpr ⟨(x b,b.val),mem_product.mpr
        ⟨(mem_filter.mp (hx b)).1,b.property⟩,rfl⟩,?_⟩
      intro h
      obtain ⟨⟨y,c⟩,hmem,he⟩ := mem_image.mp h
      obtain ⟨hy,hc⟩ := mem_product.mp hmem
      have hxy := (win b y c (mem_sdiff.mp hy).1 hc he.symm).2
      exact (mem_sdiff.mp hy).2 (hxy ▸ hx b)
    have le := card_le_card sub
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe] at le
    have sub' : sums (rest A) B ⊆ sums A B := by
      apply image_mono
      exact product_subset_product sdiff_subset (Subset.refl _)
    rw [card_sdiff_of_subset sub'] at le
    have hs := card_le_card sub'
    rw [Nat.succ_mul]; omega

theorem round_lower {A : Finset (J → ℝ)} {n} (hr : Rounds A n)
    (M : ℝ) (h : ∀ S ⊆ A, ((outer S).card:ℝ) ≤ M) :
    (A.card:ℝ) ≤ n*M := by
  induction hr with
  | empty => simp
  | @step A n _ _ ih =>
    have hs : outer A ⊆ A := filter_subset _ _
    have hcard : (rest A).card + (outer A).card = A.card := card_sdiff_add_card_eq_card hs
    have hc : ((rest A).card:ℝ) + (outer A).card = A.card := by exact_mod_cast hcard
    have hl := ih (fun S hS => h S (hS.trans sdiff_subset))
    push_cast
    linarith [h A (Subset.refl _)]
end Grid
