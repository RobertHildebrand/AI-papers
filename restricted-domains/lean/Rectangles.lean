import Irred
import Rounds
open Finset
open scoped Classical
noncomputable section
namespace Grid
variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq I]
def rect (Q : J → ℕ) : Finset (J → ℝ) :=
  univ.image fun x : Pts Q => fun i => ((x i).val : ℝ)

theorem rect_card (Q : J → ℕ) : (rect Q).card = ∏ i, Q i := by
  unfold rect
  rw [card_image_of_injective]
  · simp [Pts,Fintype.card_pi]
  intro x y h
  funext i
  apply Fin.ext
  have e := congrFun h i
  change ((x i).val:ℝ) = (y i).val at e
  exact_mod_cast e

theorem mem_rect (Q : J → ℕ) {x} :
    x ∈ rect Q ↔ ∃ u : J → ℕ, (∀ i, u i < Q i) ∧ emb u = x := by
  constructor
  · intro h
    obtain ⟨y,_,rfl⟩ := mem_image.mp h
    exact ⟨fun i => (y i).val,fun i => (y i).isLt,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    exact mem_image.mpr ⟨fun i => ⟨u i,hu i⟩,mem_univ _,rfl⟩

theorem rect_sum {Q : J → ℕ} {A B : Finset (J → ℝ)} (ha : A ⊆ rect Q) (hb : B ⊆ rect Q) :
    (sums A B).card ≤ 2^Fintype.card J * (rect Q).card := by
  have hsub : sums A B ⊆ rect (fun i => 2 * Q i) := by
    intro z hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨u,hu,he⟩ := (mem_rect Q).mp (ha hx)
    obtain ⟨v,hv,hf⟩ := (mem_rect Q).mp (hb hy)
    refine (mem_rect _).mpr ⟨fun i => u i + v i,fun i => ?_,?_⟩
    · change u i + v i < 2 * Q i; have := hu i; have := hv i; omega
    · change emb u = x at he; change emb v = y at hf; change _ = x+y; rw [← he,← hf]; ext i; simp [emb]
  simpa [rect_card,prod_mul_distrib] using card_le_card hsub

def constD (d : ℕ) : ℝ := 4 * (8*((d:ℝ)+1))^(d+1) * 3^d

theorem outer_bound {q : I → ℕ} {H : ℕ} {C : ℝ} (ha : Andrews (Fintype.card I+1) C)
    (A : Finset (Option I → ℝ)) (sub : A ⊆ rect (sides q H)) (s : Finset I) :
    ((outer A).card:ℝ) ≤ C * cost q H s := by
  choose u hb hu using fun x : ↥(outer A) =>
    (mem_rect _).mp (sub (mem_filter.mp x.property).1)
  rw [← Fintype.card_coe]
  apply layer_count ha u hb
  intro x
  obtain ⟨a,h⟩ := (outer_spec (mem_filter.mp x.property).1).mp x.property
  refine ⟨a,fun y ne => ?_⟩
  change form a (emb (u y)) < form a (emb (u x))
  rw [hu,hu]
  exact h _ (mem_filter.mp y.property).1 (fun eq => ne (Subtype.ext eq))

theorem lower_rect (q : I → ℕ) {H : ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hmax : ∀ i, q i ≤ H) :
    ∃ s B, (∀ t, cost q H s ≤ cost q H t) ∧ B ⊆ rect (sides q H) ∧
      B ⊆ outer B ∧ cost q H s ≤ constD (Fintype.card I) * B.card := by
  obtain ⟨s,A,hmin,hsep,hc,_⟩ := extremal hH hq hmax
  let f := fun x : Point q H => emb (coords x)
  have hi : Function.Injective f := by
    intro x y h
    have he (j) : coords x j = coords y j := by
      have e := congrFun h j
      simp only [f,emb] at e
      exact_mod_cast e
    exact Prod.ext (funext fun i => Fin.ext (he (some i))) (Fin.ext (he none))
  refine ⟨s,A.image f,hmin,?_,?_,by rwa [card_image_of_injective _ hi]⟩
  · intro v hv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hv
    refine (mem_rect _).mpr ⟨coords x,?_,rfl⟩
    rintro (_|i)
    · exact x.2.isLt
    · exact (x.1 i).isLt
  · intro v hv
    apply (outer_spec hv).mpr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨a,b,h⟩ := hsep x hx
    let c : Option I → ℝ := fun j => Option.elim j b a
    have he (z : Point q H) : form c (f z) = lin a b z := by
      change value c (coords z) = _
      unfold value; rw [Fintype.sum_option]; rfl
    refine ⟨c,?_⟩
    intro y hy hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    rw [he,he]
    exact h _ hz (fun eq => hn (congrArg f eq))

omit [DecidableEq I] in
theorem rect_volume (q : I → ℕ) (H : ℕ) :
    ((rect (sides q H)).card:ℝ) = volume q H := by
  rw [rect_card,Fintype.prod_option,Nat.cast_mul,Nat.cast_prod]; rfl

theorem peeling_bounds (q : I → ℕ) {H : ℕ} (hH : 1 ≤ H) (hq : ∀ i, 0 < q i)
    (hmax : ∀ i, q i ≤ H) {C : ℝ} (ha : Andrews (Fintype.card I+1) C) :
    ∃ s, (∀ t, cost q H s ≤ cost q H t) ∧
      (∀ A ⊆ rect (sides q H), ∀ n, Rounds A n →
        (n:ℝ) ≤ constD (Fintype.card I) * 2^(Fintype.card I+1) * (scale q H s)^2) ∧
      (∀ n, Rounds (rect (sides q H)) n → (scale q H s)^2 ≤ n*C) := by
  obtain ⟨s,B,hmin,hsub,hv,hc⟩ := lower_rect q hH hq hmax
  have hH' : (0:ℝ) < H := by exact_mod_cast hH
  have hprod (t : Finset I) : 0 < ∏ i ∈ t, (q i:ℝ) :=
    prod_pos fun i _ => by exact_mod_cast hq i
  have hp : 0 < scale q H s ^ 2 := pow_pos (Real.rpow_pos_of_pos (mul_pos hH' (hprod s)) _) _
  have hv0 : 0 < volume q H := mul_pos hH' (hprod univ)
  have hd : 0 ≤ constD (Fintype.card I) := by unfold constD; positivity
  refine ⟨s,hmin,?_,?_⟩
  · intro A hA n hn
    have hu := (sumset hn B hv).trans (rect_sum hA hsub)
    rw [Fintype.card_option] at hu
    have he : (n:ℝ)*B.card ≤ 2^(Fintype.card I+1) * ((rect (sides q H)).card:ℝ) := by exact_mod_cast hu
    rw [rect_volume] at he
    unfold cost at hc
    rw [div_le_iff₀ hp] at hc
    apply le_of_mul_le_mul_right _ hv0
    calc
      _ ≤ (n:ℝ)*(constD (Fintype.card I)*B.card * scale q H s ^ 2) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
      _ = constD (Fintype.card I) * scale q H s ^ 2 * (n* (B.card:ℝ)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (mul_nonneg hd hp.le)).trans (le_of_eq (by ring))
  · intro n hn
    have h := round_lower hn _ (fun A hA => outer_bound ha A hA s)
    rw [rect_volume,cost,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hp] at h
    apply le_of_mul_le_mul_left _ hv0
    linarith
end Grid
