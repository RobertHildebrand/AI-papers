import Grid
open Finset
namespace Grid

/-- R indexes layers, A the points, B the auxiliary points and D the sumset.
A point of the current layer maximizes each specified exposing functional
over all remaining points. No generic perturbation of directions is needed. -/
theorem peeling {R A B D : Type} [LinearOrder R] [Fintype R] [Fintype B] [Fintype D]
    (layer : A → R) (add : A → B → D) (cancel : ∀ b, Function.Injective (fun a => add a b))
    (fa : B → A → ℝ) (fb : B → B → ℝ) (fd : B → D → ℝ)
    (additive : ∀ b a c, fd b (add a c) = fa b a + fb b c)
    (expose : ∀ b c, b ≠ c → fb b c < fb b b)
    (hit : ∀ r b, ∃ a, layer a = r ∧ ∀ x, r ≤ layer x → fa b x ≤ fa b a) :
    Fintype.card R * Fintype.card B ≤ Fintype.card D := by
  choose f hr hm using hit
  let g : R × B → D := fun v => add (f v.1 v.2) v.2
  have aux (r t : R) (b c : B) (le : r ≤ t)
      (h : add (f r b) b = add (f t c) c) : r = t ∧ b = c := by
    have he := congrArg (fd b) h
    rw [additive,additive] at he
    have ha := hm r b (f t c) (by rw [hr]; exact le)
    have hbc : b = c := by
      by_contra hn
      linarith [expose b c hn]
    subst c
    exact ⟨(hr r b).symm.trans ((congrArg layer (cancel b h)).trans (hr t b)), rfl⟩
  have hg : Function.Injective g := by
    rintro ⟨r,b⟩ ⟨t,c⟩ h
    rcases le_total r t with le|le
    · obtain ⟨h1,h2⟩ := aux r t b c le h
      exact Prod.ext h1 h2
    · obtain ⟨h1,h2⟩ := aux t r c b le h.symm
      exact Prod.ext h1.symm h2.symm
  simpa using Fintype.card_le_of_injective g hg

/-- A large orthant class can be retained when reflecting a grid. -/
theorem color_class {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B]
    (c : A → B) :
    ∃ b, Fintype.card A ≤ Fintype.card B * (univ.filter (fun a => c a = b)).card := by
  obtain ⟨b,_,hb⟩ := exists_max_image univ
    (fun t => (univ.filter (fun a => c a = t)).card) univ_nonempty
  use b
  rw [mul_comm,← card_univ,← card_univ]
  exact card_le_mul_card_image_of_maps_to (f := c) (fun _ _ => mem_univ _) _ hb
end Grid
