import ProfileBounds
import Zono
open Finset
open scoped Classical
noncomputable section
namespace Grid

def pack (R : ℤ) : List ℤ → ℤ
  | [] => 0
  | x :: xs => x + (R+1)*pack R xs

theorem one_test {R : ℤ} (h : 0 ≤ R) (l : List ℤ)
    (hb : ∀ x ∈ l, -R ≤ x ∧ x ≤ R) :
    pack R l = 0 ↔ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    obtain ⟨ha,hb'⟩ := List.forall_mem_cons.mp hb
    rw [pack,List.forall_mem_cons,← ih hb']
    constructor
    · intro he
      rcases lt_trichotomy (pack R l) 0 with hn|hn|hn
      · have hh : pack R l ≤ -1 := by omega
        nlinarith [ha.2]
      · exact ⟨by simpa [hn] using he,hn⟩
      have hh : 1 ≤ pack R l := by omega
      nlinarith [ha.1]
    rintro ⟨ha',ht⟩; rw [ha',ht]; ring

variable {J L N : Type} [Fintype J] [Fintype L] [Fintype N]

def endPoints (A B : Finset (N → ℝ)) (p : (N → ℝ) → L → ℝ) (j : L) (b : Bool) :=
  ∀ x ∈ A, ∃ y ∈ B, (∀ i, i ≠ j → p y i = p x i) ∧
    (if b then p x j ≤ p y j else p y j ≤ p x j)

theorem query_cover {A B : Finset (N → ℝ)} {c : J → N → ℤ} {D : Set (J → ℝ)}
    {a : L → N → ℤ} {o : L} (cv : covers c D a o) (K : ℕ)
    (j : L) (h : ∀ y ∈ B, y ∈ hull A)
    (high : endPoints A B (projRow K a) j true)
    (low : j ≠ o → endPoints A B (projRow K a) j false)
    (t) (ht : t ∈ D) (z) (hz : z ∈ B)
    (best : ∀ y ∈ B, evalObj c t y ≤ evalObj c t z) : z ∈ optimal A c t := by
  obtain ⟨u,b,ho,he⟩ := data_proj cv K t ht
  let p := projRow K a
  refine ⟨h _ hz,(opt_hull _ _ _ ?_).1⟩
  intro x hx
  have ex : ∃ y ∈ B, (∀ i, i ≠ j → p y i = p x i) ∧ u j * p x j ≤ u j * p y j := by
    by_cases h0 : 0 ≤ u j
    · obtain ⟨y,hy,e,hh⟩ := high x hx
      exact ⟨y,hy,e,mul_le_mul_of_nonneg_left hh h0⟩
    have ne : j ≠ o := by intro e; rw [e,ho] at h0; norm_num at h0
    obtain ⟨y,hy,e,hh⟩ := low ne x hx
    exact ⟨y,hy,e,mul_le_mul_of_nonpos_left hh (le_of_not_ge h0)⟩
  obtain ⟨y,hy,e,hh⟩ := ex
  apply le_trans _ (best y hy)
  rw [he,he]
  apply add_le_add_left
  change ∑ i, u i * p x i ≤ ∑ i, u i * p y i
  apply sum_le_sum
  intro i _
  by_cases hij : i = j
  · subst i; exact hh
  rw [e i hij]

theorem cell_answer (A : Finset (N → ℝ)) (c : J → N → ℤ)
    (U : Set (J → ℝ)) (x : N → ℝ) (h : ∀ s ∈ U, x ∈ optimal A c s)
    (t : J → ℝ) (ht : t ∈ closure U) : x ∈ optimal A c t := by
  have ne : U.Nonempty := by
    by_contra! he
    rw [he,closure_empty] at ht
    exact ht
  obtain ⟨s,hs⟩ := ne
  refine ⟨(h s hs).1,fun y hy => ?_⟩
  have co (v : N → ℝ) : Continuous (fun a => evalObj c a v) := by
    simp_rw [param_form]
    exact (form _).toContinuousLinearMap.continuous
  exact closure_minimal (fun u hu => (h u hu).2 y hy)
    (isClosed_le (co y) (co x)) ht
end Grid
