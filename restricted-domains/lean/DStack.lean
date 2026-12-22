import DOrder
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

variable {J : Type} [Fintype J] [DecidableEq J]
omit [DecidableEq J] in
theorem project_bound (j : J) (p : J → ℕ) (H : ℕ) :
    cap (flank j) (rect (sides p H)) ≤ cap (cube j) (rect p) * H := by
  obtain ⟨B,sub,w,e⟩ := best (flank j) (rect (sides p H))
  choose! u hu he using fun x (hx : x ∈ B) => (mem_rect _).mp (sub hx)
  let f := fun x => u x none
  let g := fun (x : Option J → ℝ) i => x (some i)
  have code (x) (hx : x ∈ B) : x = pair (f x) (g x) := by
    ext i
    cases i with
    | none => exact (congrFun (he x hx) none).symm
    | some i => rfl
  rw [← e,← card_range H]
  apply card_le_mul_card_image_of_maps_to (f:=f) (fun x hx => mem_range.mpr (hu x hx none))
  intro k _
  let X := B.filter fun x => f x = k
  have rep (x) (hx : x ∈ X) : x = pair k (g x) := by
    have h := code x (mem_filter.mp hx).1
    rw [(mem_filter.mp hx).2] at h
    exact h
  have inj : Set.InjOn g (X : Set _) := by
    intro x hx y hy h
    exact (rep x hx).trans ((congrArg (pair k) h).trans (rep y hy).symm)
  change X.card ≤ _
  rw [← card_image_of_injOn inj]
  apply cap_le
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have hb := (mem_filter.mp hx).1
    exact (mem_rect _).mpr ⟨fun i => u x (some i),fun i => hu x hb (some i),
      funext fun i => congrFun (he x hb) (some i)⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht,lt⟩ := w x (mem_filter.mp hx).1
  refine ⟨_,project_in j t ht,?_⟩
  intro v hv ne
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have h := lt y (mem_filter.mp hy).1 (fun eq => ne (congrArg g eq))
  rw [rep x hx,rep y hy,pair_form,pair_form] at h
  exact lt_of_add_lt_add_left h

def slack (L i : ℕ) := L^2-(i^2+2*i)
def stair (j : J) (L i : ℕ) (x : J → ℝ) :=
  pair i (x+Pi.single j (slack L i:ℝ))

theorem stair_eval (j : J) (L i u : ℕ) (hu : u < L)
    (t x : J → ℝ) (ht : t j = 1) :
    form (pair (2*(i:ℝ)+2) t) (stair j L u x) =
      form t x+(L:ℝ)^2+(i:ℝ)^2-((i:ℝ)-u)^2 := by
  have hie : u^2+2*u ≤ L^2 := by nlinarith [show u+1 ≤ L by omega]
  unfold stair
  rw [pair_form]
  change (2*(i:ℝ)+2)*u + form t (x+Pi.single j (slack L u:ℝ)) = _
  rw [map_add]
  have aux : form t (Pi.single j (slack L u:ℝ)) = (slack L u:ℝ) := by
    change ∑ a, t a * (Pi.single j (slack L u:ℝ) : J → ℝ) a = _
    rw [sum_eq_single j]
    · simp [ht]
    · intro a _ h; simp [Pi.single_eq_of_ne h]
    · simp
  rw [aux,slack,Nat.cast_sub hie]
  push_cast
  ring

theorem stack (j : J) (p q : J → ℕ) (H L : ℕ) (hL : L ≤ H)
    (h : L^2+q j ≤ p j) (le : ∀ i, i ≠ j → q i ≤ p i) :
    cap (cube j) (rect q) * L ≤ cap (flank j) (rect (sides p H)) := by
  obtain ⟨B,sub,w,e⟩ := best (cube j) (rect q)
  let G := B ×ˢ range L
  let f := fun z : (J → ℝ) × ℕ => stair j L z.2 z.1
  have sep (z) (hz : z ∈ G) :
      ∃ r ∈ intrinsicInterior ℝ (flank j), ∀ v ∈ G, z ≠ v → form r (f v) < form r (f z) := by
    obtain ⟨t,ht,hh⟩ := w z.1 (mem_product.mp hz).1
    have ht' := (intrinsicInterior_subset ht).1
    refine ⟨_,flank_in j t (2*(z.2:ℝ)+2) (by linarith [Nat.cast_nonneg (α:=ℝ) z.2]) ht,?_⟩
    intro v hv ne
    unfold f
    rw [stair_eval _ _ _ _ (mem_range.mp (mem_product.mp hv).2) _ _ ht',
        stair_eval _ _ _ _ (mem_range.mp (mem_product.mp hz).2) _ _ ht',sub_self]
    by_cases he : z.1 = v.1
    · have hn : (z.2:ℝ) ≠ v.2 := by
        exact_mod_cast (show z.2 ≠ v.2 from fun eq => ne (Prod.ext he eq))
      rw [he]
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
    linarith [hh v.1 (mem_product.mp hv).1 he,sq_nonneg ((z.2:ℝ)-v.2)]
  have inj : Set.InjOn f (G : Set _) := by
    intro z hz v hv he
    obtain ⟨r,_,hr⟩ := sep z hz
    by_contra ne
    exact (hr v hv ne).ne (congrArg (form r) he.symm)
  have size : (G.image f).card = cap (cube j) (rect q) * L := by
    rw [card_image_of_injOn inj];simp [G,e]
  rw [← size]
  apply cap_le
  · intro y hy
    obtain ⟨⟨x,i⟩,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp (sub (mem_product.mp hx).1)
    let a : Option J → ℕ := fun o => Option.elim o i (fun k => u k+if k=j then slack L i else 0)
    refine (mem_rect _).mpr ⟨a,?_,?_⟩
    · intro k
      cases k with
      | none => exact (mem_range.mp (mem_product.mp hx).2).trans_le hL
      | some k =>
        change u k + (if k=j then slack L i else 0) < p k
        by_cases hk : k = j
        · subst k
          rw [if_pos rfl]
          have hh := hu j
          unfold slack
          omega
        rw [if_neg hk,add_zero]
        exact (hu k).trans_le (le k hk)
    · ext k
      cases k with
      | none => rfl
      | some k => by_cases hk : k = j <;> simp [emb,a,f,stair,pair,hk]
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨r,hr,he⟩ := sep z hz
  refine ⟨r,hr,?_⟩
  intro y hy ne
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact he v hv (fun eq => ne (congrArg f eq))
end Sector
