import Grid
noncomputable section
open Finset
namespace Grid

variable {p : ℕ} [Fact p.Prime]
def small (p k : ℕ) : Finset (ZMod p) := (range k).image (fun t : ℕ => (t : ZMod p))

omit [Fact p.Prime] in
theorem small_card {k : ℕ} (h : k ≤ p) : (small p k).card = k := by
  unfold small
  rw [card_image_of_injOn,card_range]
  intro i hi j hj he
  have a := congrArg (fun z : ZMod p => z.val) he
  simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hi) h),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le (mem_range.mp hj) h)] using a

theorem small_mem {k : ℕ} {r : ZMod p} (h : k ≤ p) : r ∈ small p k ↔ r.val < k := by
  rw [small,mem_image]
  constructor
  · rintro ⟨n,hn,rfl⟩
    have hn' := mem_range.mp hn
    rwa [ZMod.val_natCast_of_lt (hn'.trans_le h)]
  · intro hr
    exact ⟨_,mem_range.mpr hr,ZMod.natCast_zmod_val r⟩

theorem quantize {k : ℕ} (hk : k ≤ p) (F : ℝ) (m : ℤ)
    (lo : (m : ℝ) ≤ p * F) (hi : p * F < (m : ℝ) + 1) :
    ((m / (p:ℤ) : ℤ) : ℝ) ≤ F ∧
    ((m : ZMod p) ∈ small p k ↔ F - ((m / (p:ℤ) : ℤ) : ℝ) < (k:ℝ)/p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (0:ℝ) < p := by exact_mod_cast hp
  have hd : ((m : ZMod p).val : ℝ) + (p:ℝ) * ((m / (p:ℤ) : ℤ) : ℝ) = (m:ℝ) := by
    have ht : ((m : ZMod p).val : ℤ) + (p:ℤ) * (m / p) = m := by
      rw [ZMod.val_intCast, Int.emod_add_mul_ediv]
    exact_mod_cast ht
  constructor
  · apply le_of_mul_le_mul_left _ hpr
    linarith [show (0:ℝ) ≤ (m : ZMod p).val by positivity]
  rw [small_mem hk,lt_div_iff₀ hpr]
  constructor
  · intro h
    have h' : ((m : ZMod p).val : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith
  · intro h
    have h' : ((m : ZMod p).val : ℝ) < k := by linarith
    exact_mod_cast h'

variable {I X : Type} [Fintype I] [Fintype X]
def num (u : I → ℕ) (m : ℤ) (s : Sample I (ZMod p)) : ℤ :=
  m + (∑ i, ((s.1 i).val : ℤ) * u i) + s.2.val

theorem num_mod (u : I → ℕ) (m : ℤ) (s : Sample I (ZMod p)) :
    (num u m s : ZMod p) = residue (fun i => (u i : ZMod p)) (m : ZMod p) s := by
  simp [num,residue]

def tilt (s : Sample I (ZMod p)) (i : I) : ℝ := ((s.1 i).val : ℝ) / p
def intercept (b : ℝ) (s : Sample I (ZMod p)) := b + (s.2.val : ℝ)/p

theorem num_err (u : I → ℕ) (m : ℤ) (s : Sample I (ZMod p)) (b : ℝ) (w : I → ℝ) :
    p * graph (intercept b s) (tilt s) w (fun i => u i) - (num u m s : ℝ) =
    p * graph b 0 w (fun i => u i) - m := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (p:ℝ) ≠ 0 := by positivity
  simp only [graph,intercept,tilt,num,Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    Pi.zero_apply,zero_mul, sum_sub_distrib,sum_const_zero,mul_add,mul_sub,mul_sum]
  have h : (∑ i, (p:ℝ) * (((s.1 i).val : ℝ) / p * u i)) =
      ∑ i, ((s.1 i).val : ℝ) * u i := by
    apply sum_congr rfl
    intro i _
    field_simp
  rw [h]
  field_simp
  ring

/-- With finite-field tilts, all floors and heights are constructed internally. -/
theorem rounded {k H : ℕ} (hk : k ≤ p) (u : X → I → ℕ)
    (inj : Function.Injective u) (box : ∀ x i, u x i < p)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (b : ℝ)
    (N : X → Finset X) (irr : ∀ x, x ∉ N x)
    (sparse : ∀ x, (N x).card * ((k:ℝ)/p) ≤ (1:ℝ)/2)
    (far : ∀ i j, i ≠ j → j ∉ N i →
      (k:ℝ)/p ≤ gap w (fun l => u i l) (fun l => u j l))
    (rangeH : ∀ (s : Sample I (ZMod p)) i,
      graph (intercept b s) (tilt s) w (fun l => u i l) ∈ Set.Ico (0:ℝ) (H:ℝ)) :
    ∃ (z : X → ℤ) (G : Finset X) (a : I → ℝ),
      (Fintype.card X : ℝ) * ((k:ℝ)/p/2) ≤ G.card ∧
      (∀ i, 0 ≤ z i ∧ z i < H) ∧
      ∀ i ∈ G, ∀ j, i ≠ j →
        score a w (fun l => u i l) (fun l => u j l) (z j) <
        score a w (fun l => u i l) (fun l => u i l) (z i) := by
  classical
  let U : X → I → ℝ := fun i l => u i l
  let x : X → I → ZMod p := fun i l => u i l
  let m : X → ℤ := fun i => ⌊(p:ℝ) * graph b 0 w (U i)⌋
  let z := fun (s : Sample I (ZMod p)) i => num (u i) (m i) s / (p:ℤ)
  let F := fun (s : Sample I (ZMod p)) i => graph (intercept b s) (tilt s) w (U i)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : (p:ℝ) ≠ 0 := by positivity
  have hxi : Function.Injective x := by
    intro i j h
    apply inj
    funext l
    have ht := congrArg ZMod.val (congrFun h l)
    simpa only [x,ZMod.val_natCast_of_lt (box i l), ZMod.val_natCast_of_lt (box j l)] using ht
  have aux (s : Sample I (ZMod p)) (i : X) (r : ℕ) (hr : r ≤ p) :
      (z s i : ℝ) ≤ F s i ∧
      (residue (x i) (m i : ZMod p) s ∈ small p r ↔ F s i - (z s i : ℝ) < (r:ℝ)/p) := by
    have he : (p:ℝ) * F s i - (num (u i) (m i) s : ℝ) =
        p * graph b 0 w (U i) - m i := num_err _ _ _ _ _
    have hl : (m i : ℝ) ≤ p * graph b 0 w (U i) := Int.floor_le _
    have hu : p * graph b 0 w (U i) < (m i : ℝ) + 1 := Int.lt_floor_add_one _
    have q := quantize hr (F s i) (num (u i) (m i) s) (by linarith) (by linarith)
    rw [num_mod] at q
    exact q
  have dens : (k:ℝ)/p * Fintype.card (ZMod p) = ((small p k).card : ℝ) := by
    rw [ZMod.card,small_card hk,div_mul_cancel₀ _ hpr]
  obtain ⟨s,G,hG,hscore⟩ := exposed x hxi (fun i => (m i : ZMod p)) N irr (small p k)
    _ dens (by positivity) sparse U w hw tilt (intercept b) z far
    (fun s i => (aux s i k hk).1) (fun s i => (aux s i k hk).2)
  refine ⟨z s,G,tilt s,hG,?_,hscore⟩
  intro i
  have ran : 0 ≤ F s i ∧ F s i < H := rangeH s i
  obtain ⟨hl,hr⟩ := aux s i p le_rfl
  rw [small_mem le_rfl,div_self hpr] at hr
  have hu := hr.mp (ZMod.val_lt _)
  have low : (-1:ℤ) < z s i := by
    have h : (-1:ℝ) < z s i := by linarith [ran.1]
    exact_mod_cast h
  have high : z s i < (H:ℤ) := by exact_mod_cast hl.trans_lt ran.2
  omega
end Grid
