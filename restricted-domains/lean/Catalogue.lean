import Algorithms
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N J L : Type} [Fintype N] [Fintype J] [Fintype L]
variable {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}
set_option maxHeartbeats 1000000
theorem catalogue {K} {a : L → N → ℤ} {o} (hn : A.Nonempty)
    (sub : A ⊆ rect (fun _ => K+1)) (cv : covers c D a o)
    {m : L → ℕ} (hw : ∀ i, weight (a i) ≤ m i) (j : L) :
    ∃ B ⊆ A, B.Nonempty ∧ B.card ≤ (if j = o then 1 else 2) *
      (∏ i : ↥(sl j), (K*m i+1)) ∧ ∀ t ∈ D, ∀ z ∈ B,
      (∀ y ∈ B, evalObj c t y ≤ evalObj c t z) → z ∈ optimal A c t := by
  let p := projRow K a
  let key := fun x => fun i : ↥(sl j) => p x i
  let S := A.image key
  let R : Finset Bool := if j = o then {true} else univ
  have card : S.card ≤ ∏ i : ↥(sl j), (K*m i+1) := by
    rw [← rect_card]
    apply card_le_card
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hb,he⟩ := (mem_rect _).mp (row_box a hw sub (mem_image_of_mem _ hx))
    exact (mem_rect _).mpr ⟨fun i => u i,fun i => hb i,funext fun i => congrFun he i⟩
  let f := fun b x => if b = true then p x j else -p x j
  have select (w : Bool × (↥(sl j) → ℝ)) (h : w ∈ R ×ˢ S) :
      ∃ y ∈ A, key y = w.2 ∧ ∀ x ∈ A, key x = w.2 → f w.1 x ≤ f w.1 y := by
    obtain ⟨x,hx,e⟩ := mem_image.mp (mem_product.mp h).2
    obtain ⟨y,hy,hy'⟩ := exists_max_image (A.filter fun x => key x = w.2) (f w.1)
      ⟨x,mem_filter.mpr ⟨hx,e⟩⟩
    exact ⟨y,(mem_filter.mp hy).1,(mem_filter.mp hy).2,
      fun z hz ez => hy' z (mem_filter.mpr ⟨hz,ez⟩)⟩
  choose! v hv eq mx using select
  let B := (R ×ˢ S).image v
  have ep (b : Bool) (hb : b ∈ R) : endPoints A B p j b := by
    intro x hx
    have hh : (b,key x) ∈ R ×ˢ S := mem_product.mpr ⟨hb,mem_image_of_mem _ hx⟩
    refine ⟨_,mem_image_of_mem v hh,fun i hi => ?_,?_⟩
    · exact (congrFun (eq _ hh) (⟨i,by simp [sl,hi]⟩ : ↥(sl j)))
    · cases b <;> simpa [f] using mx _ hh x hx rfl
  have ht := ep true (by unfold R;split <;> simp)
  have hs : B ⊆ A := by
    intro y hy
    obtain ⟨w,h,rfl⟩ := mem_image.mp hy
    exact hv _ h
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy,_⟩ := ht x hx
  refine ⟨B,hs,⟨y,hy⟩,?_,query_cover cv K j (fun _ h => gen_mem (hs h)) ht
    (fun h => ep false (by simp [R,h]))⟩
  apply le_trans card_image_le
  rw [card_product,show R.card = if j=o then 1 else 2 by unfold R;split <;> simp]
  exact Nat.mul_le_mul_left _ card
end Grid
