import EWin
import EMem
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {J : Type} [Fintype J] [DecidableEq J]
def valid (B : Finset (J → ℝ)) (l : J → ℕ) (d : J → J) (M : ℕ) :=
  ∀ x ∈ B, ∃ r : J → ℝ,
    (∀ i, 1 < l i → 0 < (M:ℝ)*r (d i) ∧ 0 ≤ r i ∧ r i ≤ (M:ℝ)*r (d i)) ∧
    ∀ y ∈ B, x ≠ y → form r y < form r x

theorem many (q l : J → ℕ) (d : J → J) (M : ℕ)
    (hd : ∀ i, l (d i) = 1) (hc : ∀ i, 1 < l i → q i*l i^2 ≤ q (d i))
    (B : Finset (J → ℝ)) (hB : B ⊆ rect q) (w : valid B l d M) :
    B.card * (∏ i, l i) ≤ vnum (rect (fun i => dilation J M * (q i*l i))) := by
  let G := B ×ˢ (univ : Finset (Pts l))
  let f := fun z : (J → ℝ) × Pts l => place q d M z.2 z.1
  have sep (z) (hz : z ∈ G) : ∃ a, ∀ v ∈ G, z ≠ v → form a (f v) < form a (f z) := by
    obtain ⟨r,hr,h⟩ := w z.1 (mem_product.mp hz).1
    refine ⟨tiltK r d M z.2,?_⟩
    intro v hv ne
    have hb := (mem_product.mp hv).1
    apply win_many q l d M z.2 v.2 r z.1 v.1 hd hr (hB hb) (h _ hb)
    by_contra! hh
    exact ne (Prod.ext hh.1 hh.2)
  have inj : Set.InjOn f (G : Set _) := by
    intro x hx y hy h
    obtain ⟨a,ha⟩ := sep x hx
    by_contra ne
    exact (ha y hy ne).ne (congrArg (form a) h.symm)
  have sz : (G.image f).card = B.card * (∏ i, l i) := by
    rw [card_image_of_injOn inj]
    simp [G,card_product,Pts,Fintype.card_pi]
  rw [← sz]
  apply (vertex_max _).2
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact place_mem q l d M hc z.2 (hB (mem_product.mp hz).1)
  intro y hy
  apply (outer_spec hy).mpr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨a,h⟩ := sep z hz
  refine ⟨a,?_⟩
  intro x hx ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact h u hu (fun eq => ne (congrArg f eq))
theorem many_upper {I : Type} [Fintype I] [DecidableEq I] (d : Option I → Option I) (M : ℕ) (b l : I → ℕ) (N : ℕ) (hb : ∀ i, 0 < b i)
    (hn : 0 < N) (hlp : ∀ i, 0 < l i)
    (hd : ∀ i, sides l 1 (d i) = 1)
    (hc : ∀ i, 1 < sides l 1 i → sides b N i * sides l 1 i ^ 2 ≤ sides b N (d i))
    (Y : Finset (Option I → ℝ)) (sub : Y ⊆ rect (sides b N)) (w : valid Y (sides l 1) d M)
    {A : ℝ} (ha : Andrews (Fintype.card I + 1) A) (s : Finset I) :
    (Y.card:ℝ) ≤
      A * (dilation (Option I) M:ℝ)^(Fintype.card I + 1) * price b l N s := by
  let f := dilation (Option I) M
  let Q := effective b l
  let B := fun i => f*Q i
  have hf : 1 ≤ f := by unfold f dilation;omega
  have hfr : (1:ℝ) ≤ f := by exact_mod_cast hf
  have hc' := many (sides b N) (sides l 1) d M hd hc Y sub w
  have eq : (fun i => dilation (Option I) M * (sides b N i * sides l 1 i)) = sides B (f*N) := by
    funext i; cases i <;> simp [sides,B,Q,effective,f]
  rw [eq,Fintype.prod_option] at hc'
  simp only [sides,one_mul] at hc'
  obtain ⟨X,hX,hv,he⟩ := (vertex_max (rect (sides B (f*N)))).1
  have hi := outer_bound ha X hX s
  have hh := hc'.trans (he.ge.trans (card_le_card hv))
  have hh' := (Nat.cast_le (α:=ℝ)).mpr hh
  rw [Nat.cast_mul,Nat.cast_prod] at hh'
  let L : ℝ := ∏ i, (l i:ℝ)
  have hl (i : I) : 0 < (l i:ℝ) := by exact_mod_cast (show 0 < l i from hlp i)
  have hL : 0 < L := prod_pos (fun i _ => hl i)
  have hQ (i : I) : 0 < (Q i:ℝ) := by
    have := hb i
    have := hl i
    unfold Q effective;push_cast; positivity
  have hs : scale Q N s ≤ scale B (f*N) s := by
    have pf : 0 < (f:ℝ) := by linarith
    unfold scale
    apply Real.rpow_le_rpow _ _ (by positivity)
    · exact mul_nonneg (by positivity) (prod_nonneg fun i _ => (hQ i).le)
    · rw [Nat.cast_mul]
      apply mul_le_mul (by nlinarith [Nat.cast_nonneg (α:=ℝ) N]) _
        (prod_nonneg fun i _ => (hQ i).le) (by positivity)
      apply prod_le_prod (fun i _ => (hQ i).le)
      intro i _
      unfold B
      rw [Nat.cast_mul]
      nlinarith [hQ i]
  have hv' : volume B (f*N) = (f:ℝ)^(Fintype.card I+1) * volume b N * L := by
    simp only [volume,B,Q,effective,L,Nat.cast_mul,prod_mul_distrib,prod_const,card_univ,pow_succ]
    ring
  apply le_of_mul_le_mul_right _ hL
  apply (hh'.trans hi).trans
  unfold cost
  have hp : 0 < scale Q N s := Real.rpow_pos_of_pos (mul_pos (by positivity)
    (prod_pos fun i _ => hQ i)) _
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by unfold volume;exact mul_nonneg (by positivity) (prod_nonneg fun i _ => by positivity) :
      0 ≤ volume B (f*N)) (pow_pos hp 2) (pow_le_pow_left₀ hp.le hs 2)) ha.1)
  rw [hv']
  change _ ≤ A * (f:ℝ)^(Fintype.card I+1) * (volume b N / (scale Q N s)^2) * L
  exact le_of_eq (by ring)
end Sector
