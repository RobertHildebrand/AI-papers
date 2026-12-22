import MW
open Finset Submodule
open scoped Classical
noncomputable section
namespace Grid
variable {N J L : Type} [Fintype N] [Fintype J] [Fintype L]
variable {A : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}

theorem affine_selection (V : Submodule ℝ (N → ℝ)) (o : L) (m : L → ℕ)
    (hr : Module.finrank ℝ V = (sl o).card)
    (hs : ∀ t, ((sl o).filter fun i => m i ≤ t).card ≤ Module.finrank ℝ (shortSpace V t))
    (z : N → ℤ) (hz : weight z ≤ m o)
    (hd : ∀ t ∈ D, ∑ j, t j • vec (c j) - vec z ∈ V) :
    ∃ a, covers c D a o ∧ ∀ i, weight (a i) ≤ m i := by
  obtain ⟨b,hb,hb'⟩ := select_rows V m (sl o) hs
  have eq : rows b (sl o) = V := Submodule.eq_of_le_of_finrank_le
    (row_sub fun j hj => (hb j hj).1) (hr.le.trans hb')
  let a := Function.update b o z
  have he (i : L) (hne : i ≠ o) : a i = b i := Function.update_of_ne hne _ _
  have ho : a o = z := Function.update_self _ _ _
  have sub : V ≤ rows a (sl o) := by
    rw [← eq]
    apply row_sub
    intro j hj
    rw [← he j (mem_erase.mp hj).1]
    exact row_mem hj
  refine ⟨a,span_cover o ?_,?_⟩
  · intro t ht
    rw [ho]
    exact sub (hd t ht)
  intro j
  by_cases e : j = o
  · subst j; rw [ho]; exact hz
  rw [he j e]
  exact (hb j (mem_erase.mpr ⟨e,mem_univ _⟩)).2

theorem mw2_effective {K : ℕ} (hn : A.Nonempty) (sub : A ⊆ rect (fun _ => K+1))
    (V : Submodule ℝ (N → ℝ)) (o : L) (m : L → ℕ)
    (hr : Module.finrank ℝ V = (sl o).card)
    (hs : ∀ t, ((sl o).filter fun i => m i ≤ t).card ≤ Module.finrank ℝ (shortSpace V t))
    (z : N → ℤ) (hd : ∀ t ∈ D, ∑ j, t j • vec (c j) - vec z ∈ V) :
    (criticalRegions A c D).ncard ≤ ∏ i : ↥(sl o), (K*m i+1) := by
  let M := Function.update m o (weight z)
  have e (i : L) (hi : i ∈ sl o) : M i = m i := Function.update_of_ne (mem_erase.mp hi).1 _ _
  have h (t) : ((sl o).filter fun i => M i ≤ t) = ((sl o).filter fun i => m i ≤ t) :=
    filter_congr fun i hi => by rw [e i hi]
  obtain ⟨a,hc,hw⟩ := affine_selection V o M hr (fun t => by rw [h]; exact hs t)
    z (by simp [M]) hd
  have b := mw4 hn sub hc hw o
  rw [if_pos rfl,one_mul] at b
  exact b.trans_eq (prod_congr rfl fun i _ => by rw [e i i.property])

theorem mw5 {K : ℕ} (hn : A.Nonempty) (sub : A ⊆ rect (fun _ => K+1))
    {o m} (prof : Profile c o m) (hd : ∀ t ∈ D, t o = 1) (j : J) :
    (criticalRegions A c D).ncard ≤ (if j = o then 1 else 2) *
      ∏ i : ↥(sl j), (K*m i+1) := by
  obtain ⟨z,hz,hw⟩ := prof.offset
  have h (t) (ht : t ∈ D) : ∑ i, t i • vec (c i) - vec z ∈ rows c (sl o) := by
    rw [← add_sum_erase _ _ (mem_univ o),hd t ht,one_smul,add_comm,add_sub_assoc,← neg_sub]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (row_mem hi)) (Submodule.neg_mem _ hz)
  obtain ⟨a,hc,ha⟩ := affine_selection _ o m prof.independent
    (fun t => (prof.minima t).ge) z hw.le h
  exact mw4 hn sub hc ha j
end Grid
