import DTile
noncomputable section
open Finset
open scoped Classical
namespace Sector
open Grid Param
set_option maxHeartbeats 1600000
variable {I : Type} [Fintype I] [DecidableEq I]

variable {J : Type} [Fintype J] [DecidableEq J]
def copies (q l : J → ℕ) (j : J) :=
  l j = 1 ∧ (∀ i, 0 < l i) ∧ ∀ i, 1 < l i → q i * l i ^ 2 ≤ q j

theorem tile_mem (q l : J → ℕ) (j : J) (hc : copies q l j)
    (k : Pts l) {x : J → ℝ} (hx : x ∈ rect q) :
    tiled q j k x ∈ rect (fun i => factor J * (q i*l i)) := by
  obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp hx
  let p := fun i => 6*q i*(k i).val^2+3*(k i).val*u i
  have bd (i : J) : p i ≤ 9 * q j := by
    by_cases h : (k i).val = 0
    · simp [p,h]
    have e := (k i).isLt
    have e1 : 1 < l i := by omega
    have e2 : q i * (k i).val^2 ≤ q j := (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left e.le 2)).trans (hc.2.2 i e1)
    have e3 : (k i).val*u i ≤ q i * (k i).val^2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul (hu i).le (by nlinarith [show 1 ≤ (k i).val by omega])
    unfold p; nlinarith
  have hsum : ∑ i, p i ≤ bump q j := by
    apply (sum_le_sum (s:=univ) (fun i _ => bd i)).trans
    simp only [sum_const,card_univ,smul_eq_mul,bump]
    exact le_of_eq (by ring)
  let a := bump q j - ∑ i, p i
  let v := fun i => u i + 4*q i*(k i).val + if i = j then a else 0
  refine (mem_rect _).mpr ⟨v,?_,?_⟩
  · intro i
    by_cases h : i = j
    · subst i
      have ah : a ≤ bump q j := Nat.sub_le _ _
      have hh := hu j
      simp only [v,if_true,zero_at hc.1 k,mul_zero,add_zero,hc.1,mul_one,factor]
      unfold bump at ah
      nlinarith
    · simp only [v,if_neg h,add_zero,factor]
      have hh := Nat.mul_le_mul_left (q i) (show (k i).val+1 ≤ l i from (k i).isLt)
      nlinarith [hu i,Nat.zero_le (Fintype.card J*(q i*l i))]
  · have ca : (a:ℝ) = (bump q j:ℝ) - ∑ i, charge (q i) (k i).val (emb u i) := by
      unfold a;rw [Nat.cast_sub hsum,Nat.cast_sum]
      simp [p,charge,emb]
    ext i
    by_cases e : i = j
    · subst i
      simp [tiled,v,emb,drift,ca]
    · simp [tiled,v,emb,drift,e]

theorem replicate (q l : J → ℕ) (j : J) (hc : copies q l j) :
    cap (cube j) (rect q) * (∏ i, l i) ≤ vnum (rect (fun i => factor J * (q i*l i))) := by
  obtain ⟨B,hB,w,e⟩ := best (cube j) (rect q)
  let G := B ×ˢ (univ : Finset (Pts l))
  let f := fun z : (J → ℝ) × Pts l => tiled q j z.2 z.1
  have sep (z) (hz : z ∈ G) : ∃ a, ∀ v ∈ G, z ≠ v → form a (f v) < form a (f z) := by
    obtain ⟨r,hr,h⟩ := w z.1 (mem_product.mp hz).1
    refine ⟨normalK r z.2,?_⟩
    intro v hv ne
    have hb := (mem_product.mp hv).1
    apply tile_win q j z.2 v.2 r z.1 v.1 hc.1 (intrinsicInterior_subset hr) (hB hb) (h _ hb)
    by_contra! hh
    exact ne (Prod.ext hh.1 hh.2)
  have inj : Set.InjOn f (G : Set _) := by
    intro x hx y hy h
    obtain ⟨a,ha⟩ := sep x hx
    by_contra ne
    exact (ha y hy ne).ne (congrArg (form a) h.symm)
  have sz : (G.image f).card = cap (cube j) (rect q) * (∏ i, l i) := by
    rw [card_image_of_injOn inj]
    simp [G,card_product,e,Pts,Fintype.card_pi]
  rw [← sz]
  apply (vertex_max _).2
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact tile_mem q l j hc z.2 (hB (mem_product.mp hz).1)
  intro y hy
  apply (outer_spec hy).mpr
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨a,h⟩ := sep z hz
  refine ⟨a,?_⟩
  intro x hx ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact h u hu (fun eq => ne (congrArg f eq))
end Sector
