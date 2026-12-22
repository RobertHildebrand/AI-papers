import EMany
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J]

def mirror (q : J → ℕ) (e : J → Bool) (x : J → ℝ) :=
  fun i => if e i then (q i:ℝ)-1-x i else x i
def signTag (r : J → ℝ) := fun i => decide (r i < 0)

omit [Fintype J] in
theorem mir_inj (q : J → ℕ) (e : J → Bool) : Function.Injective (mirror q e) := by
  intro x y h
  ext i
  have hh := congrFun h i
  cases a : e i <;> simp [mirror,a] at hh <;> exact hh

theorem mir_mem (q : J → ℕ) (e : J → Bool) {x : J → ℝ} (hx : x ∈ rect q) :
    mirror q e x ∈ rect q := by
  obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp hx
  let v := fun i => if e i then q i - 1 - u i else u i
  refine (mem_rect _).mpr ⟨v,?_,?_⟩
  · intro i
    have := hu i
    unfold v;split <;> omega
  ext i
  have h := hu i
  cases he : e i
  · simp [mirror,emb,v,he]
  simp [mirror,emb,v,he,Nat.cast_sub (show u i ≤ q i - 1 by omega),
    Nat.cast_sub (show 1 ≤ q i by omega)]

theorem mir_eval (q : J → ℕ) (r x : J → ℝ) :
    form (fun i => |r i|) (mirror q (signTag r) x) =
      form r x + ∑ i, if r i < 0 then |r i| *((q i:ℝ)-1) else 0 := by
  change (∑ i, |r i| * mirror q (signTag r) x i) = (∑ i, r i*x i) + _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases h : r i < 0
  · simp [mirror,signTag,h,abs_of_neg h];ring
  simp [mirror,signTag,h,abs_of_nonneg (le_of_not_gt h)]

variable [DecidableEq J]
def dominates (q l : J → ℕ) (M : ℕ) (r : J → ℝ) (d : J → J) :=
  (∀ i, l (d i) = 1) ∧ (∀ i, 1 < l i →
    q i*l i^2 ≤ q (d i) ∧ 0 < (M:ℝ)* |r (d i)| ∧ |r i| ≤ (M:ℝ)* |r (d i)|)

theorem largest_class (q l : J → ℕ) (M : ℕ) (D : Set (J → ℝ))
    (h : ∀ r ∈ intrinsicInterior ℝ D, ∃ d, dominates q l M r d)
    (hp : 0 < cap D (rect q)) :
    ∃ (d : J → J) (Y : Finset (J → ℝ)), Y ⊆ rect q ∧ valid Y l d M ∧
      (∀ i, l (d i) = 1) ∧ (∀ i, 1 < l i → q i*l i^2 ≤ q (d i)) ∧
      cap D (rect q) ≤ Y.card * Fintype.card ((J → J) × (J → Bool)) := by
  obtain ⟨B,sub,w,e⟩ := best D (rect q)
  have hn := card_pos.mp (e.symm ▸ hp : 0 < B.card)
  choose! r hr lt using w
  letI : Nonempty (J → J) := ⟨id⟩
  choose! d hd using fun x (hx : x ∈ B) => h (r x) (hr x hx)
  let tag := fun x => (d x,signTag (r x))
  let X := fun a => B.filter fun x => tag x = a
  obtain ⟨a,ha,mx⟩ := exists_max_image (B.image tag) (fun a => (X a).card) (hn.image tag)
  obtain ⟨z,hz,ez⟩ := mem_image.mp ha
  subst a
  let A := X (tag z)
  let f := mirror q (signTag (r z))
  refine ⟨d z,A.image f,?_,?_,(hd z hz).1,fun i hi => ((hd z hz).2 i hi).1,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mir_mem q _ (sub (mem_filter.mp hx).1)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hb,he⟩ := mem_filter.mp hx
    have dd : d z = d x := (congrArg Prod.fst he).symm
    have ee : signTag (r z) = signTag (r x) := (congrArg Prod.snd he).symm
    refine ⟨fun i => |r x i|,?_,?_⟩
    · intro i hi
      rw [dd]
      exact ⟨((hd x hb).2 i hi).2.1,abs_nonneg _,((hd x hb).2 i hi).2.2⟩
    intro t ht ne
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    unfold f
    rw [ee,mir_eval,mir_eval]
    exact add_lt_add_left (lt x hb v (mem_filter.mp hv).1 (fun eq => ne (congrArg f eq))) _
  rw [card_image_of_injective _ (mir_inj _ _),← e]
  apply le_trans _ (Nat.mul_le_mul_left A.card (card_le_univ (B.image tag)))
  apply card_le_mul_card_image_of_maps_to (f:=tag) (fun _ hx => mem_image_of_mem _ hx)
  exact mx
end Sector
