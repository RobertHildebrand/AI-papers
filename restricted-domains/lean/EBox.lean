import DLP
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J]

theorem enlarge (D : Set (J → ℝ)) (b q : J → ℕ) (K : ℕ)
    (hb : ∀ i, 0 < b i) (hq : ∀ i, q i ≤ K*b i) :
    cap D (rect q) ≤ cap D (rect b) * K^Fintype.card J := by
  obtain ⟨B,sub,w,e⟩ := best D (rect q)
  choose! u hu heu using fun x (hx : x ∈ B) => (mem_rect _).mp (sub hx)
  let f := fun x i => u x i / b i
  let S := Fintype.piFinset (fun _ : J => range K)
  have card : S.card = K^Fintype.card J := by simp [S,Fintype.card_piFinset]
  rw [← e,← card]
  apply card_le_mul_card_image_of_maps_to (f:=f)
  · intro x hx
    exact Fintype.mem_piFinset.mpr fun i => mem_range.mpr
      ((Nat.div_lt_iff_lt_mul (hb i)).mpr ((hu x hx i).trans_le (hq i)))
  intro k _
  let X := B.filter fun x => f x = k
  have wx : wins D X := by
    intro x hx
    obtain ⟨t,ht,h⟩ := w x (mem_filter.mp hx).1
    exact ⟨t,ht,fun y hy => h y (mem_filter.mp hy).1⟩
  apply trans_cap X (rect b) wx (fun i => ((b i*k i:ℕ):ℝ))
  intro x hx
  obtain ⟨hb',hk⟩ := mem_filter.mp hx
  refine (mem_rect _).mpr ⟨fun i => u x i % b i,fun i => Nat.mod_lt _ (hb i),?_⟩
  ext i
  have hi : u x i / b i = k i := congrFun hk i
  have he := Nat.mod_add_div (u x i) (b i)
  rw [hi] at he
  have val : (u x i:ℝ) = x i := congrFun (heu x hb') i
  change ((u x i % b i:ℕ):ℝ) = x i - ((b i * k i:ℕ):ℝ)
  rw [← val,eq_sub_iff_add_eq]
  exact_mod_cast he

variable {I : Type} [Fintype I]
theorem transport (D : Set (J → ℝ)) (U : Set (I → ℝ)) (B : Finset (J → ℝ)) (A : Finset (I → ℝ))
    (f : (J → ℝ) → I → ℝ) (sub : ∀ x ∈ B, f x ∈ A)
    (h : ∀ t ∈ intrinsicInterior ℝ D, ∃ r ∈ intrinsicInterior ℝ U,
      ∀ x ∈ B, ∀ y ∈ B, form t y < form t x → form r (f y) < form r (f x)) :
    cap D B ≤ cap U A := by
  obtain ⟨X,s,w,e⟩ := best D B
  have sep (x) (hx : x ∈ X) : ∃ r ∈ intrinsicInterior ℝ U,
      ∀ y ∈ X, x ≠ y → form r (f y) < form r (f x) := by
    obtain ⟨t,ht,lt⟩ := w x hx
    obtain ⟨r,hr,a⟩ := h t ht
    exact ⟨r,hr,fun y hy ne => a x (s hx) y (s hy) (lt y hy ne)⟩
  have inj : Set.InjOn f (X : Set _) := by
    intro x hx y hy eq
    obtain ⟨r,_,lt⟩ := sep x hx
    by_contra ne
    exact (lt y hy ne).ne (congrArg (form r) eq.symm)
  rw [← e,← card_image_of_injOn inj]
  apply cap_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact sub x (s hx)
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨r,hr,lt⟩ := sep x hx
  refine ⟨r,hr,?_⟩
  intro v hv ne
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  exact lt y hy (fun e => ne (congrArg f e))
end Sector
