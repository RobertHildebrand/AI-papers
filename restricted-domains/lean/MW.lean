import Fiber
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {N J L I : Type} [Fintype N] [Fintype J] [Fintype L] [Fintype I] [DecidableEq I]
variable {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}
def covers (c : J → N → ℤ) (D : Set (J → ℝ)) (a : L → N → ℤ) (o : L) :=
  ∀ t ∈ D, ∃ u : L → ℝ, u o = 1 ∧ ∑ j, t j • vec (c j) = ∑ j, u j • vec (a j)

omit [Fintype N] in
theorem span_cover {a : L → N → ℤ} (o : L)
    (h : ∀ t ∈ D, ∑ j, t j • vec (c j) - vec (a o) ∈ rows a (sl o)) :
    covers c D a o := by
  intro t ht
  have he := h t ht
  rw [rows,Set.image_eq_range,Submodule.mem_span_range_iff_exists_fun] at he
  obtain ⟨u,hu⟩ := he
  let v : L → ℝ := fun i => if hi : i ∈ sl o then u ⟨i,hi⟩ else 1
  have vo : v o = 1 := by simp [v,sl]
  refine ⟨v,vo,?_⟩
  rw [← add_sum_erase _ _ (mem_univ o),vo,one_smul]
  have e : ∑ i ∈ sl o, v i • vec (a i) = ∑ i : ↥(sl o), u i • vec (a i) := by
    rw [← Finset.sum_attach]
    exact sum_congr rfl fun i _ => by simp [v,i.property]
  rw [← show sl o = univ.erase o from rfl,e.trans hu,add_comm,sub_add_cancel]

theorem data_proj {a : L → N → ℤ} {o} (cv : covers c D a o) (K : ℕ)
    (t) (ht : t ∈ D) : ∃ u b, u o = 1 ∧
      ∀ x : N → ℝ, evalObj c t x = form u (projRow K a x) + b := by
  obtain ⟨u,h1,he⟩ := cv t ht
  refine ⟨u,-∑ j, u j * pad K (a j),h1,?_⟩
  intro x
  rw [dot_sum,he,← dot_sum]
  change _ = (∑ j, u j * (form (vec (a j)) x + pad K (a j))) + _
  simp [evalObj,LinearMap.sum_apply,mul_add,sum_add_distrib]

theorem row_box {K} (a : L → N → ℤ) {m : L → ℕ} (hw : ∀ i, weight (a i) ≤ m i)
    (sub : A ⊆ rect (fun _ => K+1)) :
    A.image (projRow K a) ⊆ rect (fun j => K*m j+1) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp (sub hx)
  choose v hv he using fun j => project_digit K (a j) u (fun i => Nat.lt_succ_iff.mp (hu i))
  exact (mem_rect _).mpr ⟨v,fun j => Nat.lt_succ_of_le
    ((hv j).trans (Nat.mul_le_mul_left _ (hw j))),funext he⟩

theorem mw4 {K} {a : L → N → ℤ} {o} (hn : A.Nonempty)
    (sub : A ⊆ rect (fun _ => K+1)) (cv : covers c D a o)
    {m : L → ℕ} (hw : ∀ i, weight (a i) ≤ m i) (j : L) :
    (criticalRegions A c D).ncard ≤ (if j = o then 1 else 2) *
      ∏ i : ↥(sl j), (K*m i+1) := by
  let B : Finset Bool := if j = o then {true} else univ
  let S := rect (fun i : ↥(sl j) => K*m i+1)
  have hb : B.card = if j = o then 1 else 2 := by unfold B; split <;> simp
  rw [← hb,← rect_card]
  apply fiber_bound hn (projRow K a)
  · intro x hx
    obtain ⟨u,hb',he⟩ := (mem_rect _).mp
      (row_box a hw sub (mem_image_of_mem _ hx))
    exact (mem_rect _).mpr ⟨fun i => u i,fun i => hb' i,funext fun i => congrFun he i⟩
  · intro t ht
    obtain ⟨u,b,ho,he⟩ := data_proj cv K t ht
    refine ⟨u,b,?_,fun x _ => he x⟩
    unfold B
    split
    · next h => simp [h,ho]
    · exact mem_univ _

theorem mw4_grid {K H : ℕ} {q : I → ℕ} {C : ℝ} (ha : Andrews (Fintype.card I+1) C)
    {a : Option I → N → ℤ} {o} (hn : A.Nonempty)
    (sub : A ⊆ rect (fun _ => K+1)) (cv : covers c D a o)
    (hw : ∀ j, K*weight (a j)+1 ≤ sides q H j) (s : Finset I) :
    ((criticalRegions A c D).ncard:ℝ) ≤ C*cost q H s := by
  have red : Reduces A c D (projRow K a) := by
    intro t ht
    obtain ⟨u,b,_,he⟩ := data_proj cv K t ht
    exact ⟨u,b,fun x _ => he x⟩
  rw [regions_equal]
  apply (Nat.cast_le.mpr (injection hn red).2).trans
  apply outer_bound ha _ _ s
  intro y hy
  obtain ⟨u,hu,he⟩ := (mem_rect _).mp
    (row_box a (m:=fun i => weight (a i)) (fun _ => le_rfl) sub hy)
  exact (mem_rect _).mpr ⟨u,fun i => (hu i).trans_le (hw i),he⟩
end Grid
