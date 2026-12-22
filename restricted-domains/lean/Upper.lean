import Sharp
noncomputable section
open Finset
namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Point (q : I → ℕ) (H : ℕ) := Pts q × Fin H

def lin {q : I → ℕ} {H : ℕ} (a : I → ℝ) (b : ℝ) (x : Point q H) :=
  b * x.2.val + ∑ i, a i * (x.1 i).val

def Separated {q : I → ℕ} {H : ℕ} (A : Finset (Point q H)) :=
  ∀ x ∈ A, ∃ a b, ∀ y ∈ A, x ≠ y → lin a b y < lin a b x

def LayerEstimate (q : I → ℕ) (H : ℕ) (C : ℝ) :=
  ∀ (s : Finset I) (B : Finset (Point q H)), Separated B →
    (∀ x ∈ B, ∀ y ∈ B, ∀ i ∉ s, x.1 i = y.1 i) →
    (B.card : ℝ) ≤ C * ((H:ℝ) * ∏ i ∈ s, (q i:ℝ)) / scale q H s ^ 2

theorem upper {q : I → ℕ} {H : ℕ} {C : ℝ} (andrews : LayerEstimate q H C)
    (A : Finset (Point q H)) (sep : Separated A) (s : Finset I) :
    (A.card:ℝ) ≤ C * cost q H s := by
  classical
  let Y := (i : ↥(sᶜ : Finset I)) → Fin (q i.val)
  let f : Point q H → Y := fun x i => x.1 i.val
  apply cut_upper q H s A f C
  · have he : Fintype.card Y = ∏ i ∈ sᶜ, q i := by
      simp only [Y,Fintype.card_pi,Fintype.card_fin]
      exact (prod_subtype (sᶜ : Finset I) (fun _ => Iff.rfl) q).symm
    rw [he,Nat.cast_prod,volume,← prod_compl_mul_prod s (fun i => (q i:ℝ))]
    ring
  · intro y
    apply andrews
    · intro x hx
      obtain ⟨a,b,h⟩ := sep x (mem_filter.mp hx).1
      exact ⟨a,b,fun v hv => h v (mem_filter.mp hv).1⟩
    · intro x hx z hz i hi
      have he : f x = f z := (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm
      exact congrFun he ⟨i,mem_compl.mpr hi⟩

theorem extremal {q : I → ℕ} {H : ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hmax : ∀ i, q i ≤ H) :
    ∃ (s : Finset I) (A : Finset (Point q H)),
      (∀ t, cost q H s ≤ cost q H t) ∧ Separated A ∧
      cost q H s ≤ 4 * (8*((Fintype.card I:ℝ)+1))^(Fintype.card I+1) *
        3^Fintype.card I * A.card ∧
      ∀ C, LayerEstimate q H C → ∀ B : Finset (Point q H),
        Separated B → (B.card:ℝ) ≤ C * cost q H s := by
  classical
  obtain ⟨s,n,z,G,a,w,hmin,hn,hz,hc,he⟩ := sharp_lower q hH hq hmax
  let f : Pts n → Point q H := fun x =>
    (fun i => ⟨(x i).val,(x i).isLt.trans_le (hn i)⟩,
      ⟨(z x).toNat,by have := hz x; omega⟩)
  have hf : Function.Injective f := by
    intro x y h
    funext i
    exact Fin.ext (congrArg (fun v : Point q H => (v.1 i).val) h)
  refine ⟨s,G.image f,hmin,?_,by rwa [card_image_of_injective _ hf],fun C h B hb => upper h B hb s⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  let d : I → ℝ := fun i => -(a i - 2*w i*(x i).val)
  have hid (y : Pts n) : lin d 1 (f y) =
      score a w (fun i => (x i).val) (fun i => (y i).val) (z y) := by
    have hy : ((z y).toNat:ℝ) = z y := by exact_mod_cast Int.toNat_of_nonneg (hz y).1
    simp only [lin,d,f,score,hy,one_mul,neg_mul,sum_neg_distrib,sub_eq_add_neg]
  refine ⟨d,1,?_⟩
  intro v hv hne
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  rw [hid,hid]
  exact he x hx y (fun h => hne (congrArg f h))
end Grid
