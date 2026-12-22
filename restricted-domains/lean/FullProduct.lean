import Roof
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {I N : Type} [Fintype I] [DecidableEq I] [Fintype N]

theorem product_roof {R : Type} [Fintype R] (L : I → ℕ) (H : ℕ)
    (x : R → I → ℕ) (z : R → ℕ) (t : R → I → ℝ)
    (hx : ∀ r, Inside L (x r)) (hz : ∀ r, z r ≤ H)
    (hs : ∀ r s, r ≠ s → (z s:ℝ) + value (t r) (x s) < z r + value (t r) (x r))
    (hc : ∏ i, (L i+1) ≤ Fintype.card R) : ∑ i, tri (L i/2) ≤ H := by
  let q := fun i => L i + 1
  let f : R → Pts q := fun r i => ⟨x r i,Nat.lt_succ_of_le (hx r i)⟩
  have inj : Function.Injective f := by
    intro r s e
    by_contra ne
    have eq : x r = x s := funext fun i => congrArg Fin.val (congrFun e i)
    have h1 := hs r s ne
    have h2 := hs s r (Ne.symm ne)
    rw [eq] at h1 h2
    linarith
  have hcard : Fintype.card (Pts q) ≤ Fintype.card R := by simpa [Pts,q,Fintype.card_pi] using hc
  have sur : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj,le_antisymm (Fintype.card_le_of_injective f inj) hcard⟩).2
  have ex (u) (hu : Inside L u) : ∃ r, x r = u := by
    obtain ⟨r,hr⟩ := sur (fun i => ⟨u i,Nat.lt_succ_of_le (hu i)⟩)
    exact ⟨r,funext fun i => congrArg Fin.val (congrFun hr i)⟩
  obtain ⟨r,_⟩ := ex (fun _ => 0) (fun _ => Nat.zero_le _)
  letI : Nonempty R := ⟨r⟩
  choose! g hg using ex
  apply roof_required (z:=fun u => z (g u))
  intro u hu
  refine ⟨hz _,t (g u),?_⟩
  intro v hv ne
  have hne : g u ≠ g v := fun e => ne ((hg u hu).symm.trans ((congrArg x e).trans (hg v hv)))
  simpa only [hg u hu,hg v hv] using hs _ _ hne

def lengths (K : ℕ) (m : Option I → ℕ) := fun i => K*m (some i)
def capacity (K : ℕ) (m : Option I → ℕ) := ∏ i, (K*m (some i)+1)
def threshold (K : ℕ) (m : Option I → ℕ) := ∑ i, tri (K*m (some i)/2)

theorem cap_eq (K : ℕ) (m : Option I → ℕ) :
    ∏ i : ↥(sl (none : Option I)), (K*m i+1) = capacity K m := by
  let f := fun j => K*m j+1
  have he : ∏ i : ↥(sl (none : Option I)), f i = ∏ i ∈ sl (none : Option I), f i := by
    rw [← Finset.prod_attach (sl (none : Option I)) f]
    rfl
  rw [he]
  apply Nat.eq_of_mul_eq_mul_left (show 0 < f none by unfold f; omega)
  have ee : sl (none:Option I) = univ.erase none := by ext; simp [sl]
  rw [ee,mul_prod_erase _ f (mem_univ none),Fintype.prod_option]
  rfl

variable {K : ℕ} {m : Option I → ℕ} {A : Finset (N → ℝ)}
    {c : Option I → N → ℤ} {D : Set (Option I → ℝ)}
theorem capacity_upper (hn : A.Nonempty) (sub : A ⊆ rect (fun _ => K+1))
    (prof : Profile c none m) (hd : ∀ t ∈ D, t none = 1) :
    (criticalRegions A c D).ncard ≤ capacity K m := by
  have e := mw5 hn sub prof hd none
  rwa [if_pos rfl,one_mul,cap_eq] at e

set_option maxHeartbeats 1200000
theorem capacity_necessary (hn : A.Nonempty) (sub : A ⊆ rect (fun _ => K+1))
    (prof : Profile c none m) (hd : ∀ t ∈ D, t none = 1)
    (hc : capacity K m ≤ (criticalRegions A c D).ncard) :
    threshold K m ≤ K*m none := by
  obtain ⟨z,hz,hw⟩ := prof.offset
  have h (t) (ht : t ∈ D) : ∑ i, t i • vec (c i) - vec z ∈ rows c (sl none) := by
    have ee : sl (none:Option I) = univ.erase none := by ext; simp [sl]
    rw [ee] at hz ⊢
    rw [← add_sum_erase _ _ (mem_univ none),hd t ht,one_smul,add_comm,add_sub_assoc,← neg_sub]
    exact Submodule.add_mem _ (Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (row_mem hi)) (Submodule.neg_mem _ hz)
  obtain ⟨a,cv,ha⟩ := affine_selection _ none m prof.independent
    (fun t => (prof.minima t).ge) z hw.le h
  let R := critical A c D
  letI : Fintype R := (critical_finite hn c D).fintype
  choose t ht he x hx hf using fun F : ↥R => critical_rep hn F.property
  choose u b hu hv using fun F => data_proj cv K (t F) (ht F)
  choose v hb hv' using fun F =>
    (mem_rect _).mp (row_box a ha sub (mem_image_of_mem _ (hx F)))
  let y := fun F i => v F (some i)
  let w := fun F i => u F (some i)
  have e (F G) : evalObj c (t F) (x G) = (v G none:ℝ) + value (w F) (y G) + b F := by
    rw [hv,← hv']
    change (∑ i, u F i * (v G i:ℝ)) + b F = _
    rw [Fintype.sum_option,hu,one_mul]
    rfl
  apply product_roof (lengths K m) _ y (fun F => v F none) w
    (fun F i => Nat.lt_succ_iff.mp (hb F (some i))) (fun F => Nat.lt_succ_iff.mp (hb F none))
  · intro F G ne
    have hopt : x F ∈ optimal A c (t F) := by rw [he]; exact hf F
    have lt : evalObj c (t F) (x G) < evalObj c (t F) (x F) := by
      by_contra! hge
      have mm : x G ∈ optimal A c (t F) :=
        ⟨gen_mem (hx G),fun u' hu' => (hopt.2 _ hu').trans hge⟩
      rw [he] at mm
      exact ne (Subtype.ext (common_opt F.property G.property mm (hf G)))
    rw [e,e] at lt
    exact lt_of_add_lt_add_right lt
  · rw [regions_equal] at hc
    change capacity K m ≤ R.ncard at hc
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hc
    exact hc
end Grid
