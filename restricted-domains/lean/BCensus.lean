import BFlag
open Finset
open scoped Classical
noncomputable section
namespace Body
open Grid
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem congr_vec {x y : J → ℤ} {n : ℕ} (h : red n x = red n y) :
    ∃ z : J → ℤ, ∀ i, x i - y i = (n:ℤ)*z i := by
  have aux (i) : ∃ v : ℤ, x i - y i = (n:ℤ)*v :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (congrFun h.symm i)
  exact Classical.skolem.mp aux

omit [DecidableEq J] in
theorem split_count (D : ℕ → Set (J → ℤ)) (A : Finset (J → ℤ)) (r T : ℕ)
    (stop : Set.InjOn (red (r*2^T)) (A : Set (J → ℤ)))
    (step : ∀ k, ∀ x ∈ A, ∀ y ∈ A, ∀ z : J → ℤ,
      (∀ i, x i - y i = ((r*2^k:ℕ):ℤ)*z i) → z ∈ D k)
    (k n : ℕ) (eq : k+n=T) (s : Finset (J → ℤ)) (sub : s ⊆ A)
    (same : ∀ x ∈ s, ∀ y ∈ s, red (r*2^k) x = red (r*2^k) y) :
    s.card ≤ 2^(∑ j ∈ range n, rank D (k+j)) := by
  induction n generalizing k s with
  | zero =>
    simp only [range_zero,sum_empty,pow_zero]
    rw [Nat.add_zero] at eq
    subst k
    exact card_le_one.mpr fun x hx y hy => stop (sub hx) (sub hy) (same x hx y hy)
  | succ n ih =>
    by_cases hn : s.Nonempty
    case neg => simp [not_nonempty_iff_eq_empty.mp hn]
    obtain ⟨y,hy⟩ := hn
    choose! z hz using fun x hx => congr_vec (same x hx y hy)
    let f := fun x => red 2 (z x)
    let U := W D k
    letI : Fintype U := Fintype.ofFinite U
    let B := (univ : Finset U).image (fun v => v.val)
    have mem (x) (hx : x ∈ s) : f x ∈ B := by
      have h : f x ∈ U := Submodule.subset_span
        ⟨z x,step k x (sub hx) y (sub hy) _ (hz x hx),rfl⟩
      exact mem_image.mpr ⟨⟨f x,h⟩,mem_univ _,rfl⟩
    have cb : B.card ≤ 2^rank D k := by
      apply card_image_le.trans
      rw [card_univ,Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
      exact le_rfl
    let N := 2^(∑ j ∈ range n, rank D (k+1+j))
    have fibers (v) (_ : v ∈ B) : (s.filter fun x => f x = v).card ≤ N := by
      apply ih (k+1) (by omega) _ (Subset.trans (filter_subset _ _) sub)
      intro a ha b hb
      obtain ⟨ha,ea⟩ := mem_filter.mp ha
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      obtain ⟨u,hu⟩ := congr_vec (x:=z a) (y:=z b) (n:=2) (ea.trans eb.symm)
      funext i
      apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
      refine ⟨-u i,?_⟩
      have p := hz a ha i
      have q := hz b hb i
      have t := hu i
      push_cast at p q t ⊢
      rw [pow_succ]
      linear_combination q - p - (r:ℤ)*2^k*t
    refine (card_le_mul_card_image_of_maps_to mem N fibers).trans ?_
    rw [sum_range_succ',pow_add]
    have eqn : (∑ j ∈ range n, rank D (k+(j+1))) = ∑ j ∈ range n, rank D (k+1+j) :=
      sum_congr rfl fun j _ => congrArg (rank D) (by omega)
    rw [eqn,Nat.add_zero]
    exact Nat.mul_le_mul_left N cb

omit [DecidableEq J] in
theorem census (D : ℕ → Set (J → ℤ)) (A : Finset (J → ℤ)) (r T : ℕ) (hr : 0 < r)
    (stop : Set.InjOn (red (r*2^T)) (A : Set (J → ℤ)))
    (step : ∀ k, ∀ x ∈ A, ∀ y ∈ A, ∀ z : J → ℤ,
      (∀ i, x i - y i = ((r*2^k:ℕ):ℤ)*z i) → z ∈ D k) :
    A.card ≤ 2^(∑ j ∈ range T, rank D j) * r^Fintype.card J := by
  letI : NeZero r := ⟨hr.ne'⟩
  have c : (univ : Finset (J → ZMod r)).card = r^Fintype.card J := by
    simp [ZMod.card]
  rw [← c]
  apply card_le_mul_card_image_of_maps_to (f:=red r) (fun _ _ => mem_univ _)
  intro b _
  simpa only [zero_add] using split_count D A r T stop step 0 T (zero_add _)
    (A.filter fun x => red r x = b) (filter_subset _ _) (fun _ hx _ hy => by
      rw [pow_zero,mul_one];exact (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
end Body
