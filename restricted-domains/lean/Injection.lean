import Regions
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N J L : Type} [Fintype N] [Fintype J] [Fintype L]

def Reduces (A : Finset (N → ℝ)) (c : J → N → ℤ) (D : Set (J → ℝ))
    (p : (N → ℝ) → L → ℝ) :=
  ∀ t ∈ D, ∃ a b, ∀ x ∈ A, evalObj c t x = form a (p x) + b

theorem injection {A : Finset (N → ℝ)} (hn : A.Nonempty) {c : J → N → ℤ} {D : Set (J → ℝ)}
    {p : (N → ℝ) → L → ℝ} (red : Reduces A c D p) :
    (critical A c D).Finite ∧ (critical A c D).ncard ≤ (outer (A.image p)).card := by
  let B := outer (A.image p)
  have key (F) (hF : F ∈ critical A c D) :
      ∃ x ∈ A, p x ∈ B ∧ x ∈ F := by
    obtain ⟨t,ht,he⟩ := hF.2
    have hd := (intrinsicInterior_subset ht).1
    obtain ⟨a,b,h⟩ := red t hd
    obtain ⟨z,hz,hmax⟩ := max_vertex (A.image p) (hn.image _) a
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    refine ⟨x,hx,hz,?_⟩
    rw [← he]
    refine ⟨gen_mem hx,?_⟩
    apply (opt_hull (A : Set _) (evalObj c t) (evalObj c t x) ?_).1
    intro y hy
    rw [h y hy,h x hx]
    exact add_le_add_left (hmax _ (mem_image_of_mem _ hy)) b
  choose! f ha hb hf using key
  let g := fun F => p (f F)
  have hm : Set.MapsTo g (critical A c D) (B : Set _) := fun F h => hb F h
  have sub (F G) (hF : F ∈ critical A c D) (hG : G ∈ critical A c D) (eq : g F = g G) :
      F ⊆ G := by
    obtain ⟨t,ht,he⟩ := hG.2
    have hd := (intrinsicInterior_subset ht).1
    obtain ⟨a,b,h⟩ := red t hd
    have hv : f G ∈ optimal A c t := by rw [he]; exact hf G hG
    intro x hx
    have hxP : x ∈ hull A := by
      obtain ⟨s,_,hs⟩ := hF.2
      rw [← hs] at hx
      exact hx.1
    rw [← he]
    refine ⟨hxP,fun y hy => ?_⟩
    change p (f F) = p (f G) at eq
    rw [crit_tie hF hx (hf F hF) hd,h _ (ha _ hF),eq,← h _ (ha _ hG)]
    exact hv.2 y hy
  have hi : Set.InjOn g (critical A c D) := by
    intro F hF G hG e
    exact Set.Subset.antisymm (sub _ _ hF hG e) (sub _ _ hG hF e.symm)
  refine ⟨Set.Finite.of_injOn hm hi B.finite_toSet,?_⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn g hm hi B.finite_toSet

theorem critical_finite {A : Finset (N → ℝ)} (hn : A.Nonempty) (c : J → N → ℤ) (D : Set (J → ℝ)) :
    (critical A c D).Finite := by
  apply (injection (c:=c) (D:=D) (p:=id) hn ?_).1
  intro t _
  obtain ⟨a,h⟩ := represent (evalObj c t)
  exact ⟨a,0,fun x _ => by rw [h,add_zero]; rfl⟩

theorem strict_count {X : Type} [Fintype X] (u : X → N → ℝ) (hn : Nonempty X)
    (c : J → N → ℤ) (off : J) (pos : Bool) (G : Finset X)
    (sep : ∀ x ∈ G, ∃ t : J → ℝ, t off = 1 ∧ (∀ i, 0 < t i) ∧
       ∀ y, x ≠ y → evalObj c t (u y) < evalObj c t (u x)) :
    G.card ≤ (critical (univ.image u) c (chart off pos)).ncard := by
  let A := univ.image u
  let f : X → Set (N → ℝ) := fun x => {u x}
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn f _ _ (critical_finite (univ_nonempty.image _) c _)
  · intro x hx
    obtain ⟨t,ho,hp,h⟩ := sep x hx
    apply unique_critical (mem_image_of_mem u (mem_univ x)) _ off pos ho hp
    intro z hz hne
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    exact h y (fun e => hne (congrArg u e))
  · intro x hx y _ he
    obtain ⟨t,_,_,h⟩ := sep x hx
    have eq : u y = u x := show u y ∈ f x from he.symm ▸ (show u y ∈ f y from rfl)
    by_contra ne
    exact (h y ne).ne (congrArg (evalObj c t) eq)
end Grid
