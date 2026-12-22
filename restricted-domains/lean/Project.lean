import Minima
import Injection
open Finset Submodule
open scoped Classical
noncomputable section
namespace Grid
variable {J N I : Type} [Fintype J] [Fintype N] [Fintype I] [DecidableEq I]
def pad (K : ℕ) (b : N → ℤ) : ℝ := ∑ i, ((-b i).toNat:ℝ)*K
def projRow (K : ℕ) (a : J → N → ℤ) (x : N → ℝ) (j : J) :=
  form (vec (a j)) x + pad K (a j)

theorem project_digit (K : ℕ) (b : N → ℤ) (u : N → ℕ) (hu : ∀ i, u i ≤ K) :
    ∃ v : ℕ, v ≤ K*weight b ∧ (v:ℝ) = form (vec b) (emb u) + pad K b := by
  refine ⟨∑ i, ((b i).toNat*u i + (-b i).toNat*(K-u i)),?_,?_⟩
  · rw [weight,mul_sum]
    apply sum_le_sum
    intro i _
    have e : (b i).natAbs = (b i).toNat + (-b i).toNat := by omega
    rw [e,mul_add,mul_comm K,mul_comm K]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hu i)) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  change _ = (∑ i, (b i:ℝ)*(u i:ℝ)) + _
  rw [pad,← sum_add_distrib,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (hu i)]
  have h : ((b i).toNat:ℝ) - ((-b i).toNat:ℝ) = (b i:ℝ) := by
    exact_mod_cast (show ((b i).toNat:ℤ) - ((-b i).toNat:ℤ) = b i by omega)
  linear_combination (u i:ℝ) * h

theorem dot_sum (c : J → N → ℤ) (t : J → ℝ) (x : N → ℝ) :
    evalObj c t x = form (∑ j, t j • vec (c j)) x := by
  simp only [evalObj,LinearMap.sum_apply,LinearMap.smul_apply,form,LinearMap.coe_mk,
    AddHom.coe_mk,smul_eq_mul,sum_apply,Pi.smul_apply,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem projection {c a : J → N → ℤ} (K : ℕ) (hr : rows c univ ≤ rows a univ)
    (A : Finset (N → ℝ)) (D : Set (J → ℝ)) : Reduces A c D (projRow K a) := by
  intro t _
  have h : ∑ j, t j • vec (c j) ∈ rows a univ :=
    hr (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (row_mem hj))
  rw [rows,coe_univ,Set.image_univ,mem_span_range_iff_exists_fun] at h
  obtain ⟨α,hα⟩ := h
  refine ⟨α,-∑ j, α j * pad K (a j),?_⟩
  intro x _
  rw [dot_sum,← hα,← dot_sum]
  change _ = (∑ j, α j * (form (vec (a j)) x + pad K (a j))) + _
  simp [evalObj,LinearMap.sum_apply,mul_add,sum_add_distrib]

theorem lp_upper {K H : ℕ} {q : I → ℕ} {C : ℝ} (ha : Andrews (Fintype.card I+1) C)
    {c : Option I → N → ℤ} {o} {m} (prof : Profile c o m)
    (hs : ∀ j, sides q H j = K*m j + 1)
    {A : Finset (N → ℝ)} (hn : A.Nonempty) (sub : A ⊆ rect (fun _ => K+1))
    (D : Set (Option I → ℝ)) (s : Finset I) :
    (critical A c D).Finite ∧ ((critical A c D).ncard:ℝ) ≤ C * cost q H s := by
  obtain ⟨a,hw,hr⟩ := compress prof
  obtain ⟨hf,hi⟩ := injection hn (projection K hr A D)
  refine ⟨hf,le_trans (Nat.cast_le.mpr hi) (outer_bound ha _ ?_ s)⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,rfl⟩ := (mem_rect _).mp (sub hx)
  choose v hv he using fun j => project_digit K (a j) u (fun i => Nat.lt_succ_iff.mp (hu i))
  refine (mem_rect _).mpr ⟨v,?_,funext he⟩
  intro j
  rw [hs]
  exact Nat.lt_succ_of_le ((hv j).trans (Nat.mul_le_mul_left _ (hw j)))
end Grid
