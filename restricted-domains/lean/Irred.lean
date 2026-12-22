import Geometry
import Layers
open Finset
noncomputable section
namespace Grid
set_option maxHeartbeats 900000
variable {J X : Type} [Fintype J] [Fintype X]

def NoStep (P : Set (J → ℝ)) (x : J → ℝ) :=
  ∀ u : J → ℤ, (fun i => x i + (u i:ℝ)) ∈ P → (fun i => x i - (u i:ℝ)) ∈ P → u = 0

omit [Fintype J] in
theorem vertex_irred {P : Set (J → ℝ)} {x} (hx : x ∈ P.extremePoints ℝ) : NoStep P x := by
  intro u h1 h2
  have hs := (mem_extremePoints.mp hx).2 _ h1 _ h2
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,by
      ext i; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring⟩
  funext i
  have he := congrFun hs.1 i
  change x i + (u i:ℝ) = x i at he
  simpa using he

theorem residue_point (P : Set (J → ℝ)) (hp : Convex ℝ P) (u : X → J → ℕ)
    (inj : Function.Injective u) (mem : ∀ x, emb (u x) ∈ P)
    (x : X) (ir : NoStep P (emb (u x))) (r : ℕ) (hr : 1 ≤ r)
    (hj : Fintype.card J ≤ r)
    (same : ∀ x y i, (u x i : ZMod r) = (u y i : ZMod r)) :
    ∃ a, ∀ y, x ≠ y → value a (u y) < value a (u x) := by
  classical
  let A := (fun y => emb (u y)) '' ({x}ᶜ : Set X)
  have hf : A.Finite := (Set.toFinite _).image _
  by_cases out : emb (u x) ∉ convexHull ℝ A
  · obtain ⟨a,ha⟩ := outside hf out
    exact ⟨a,fun y h => ha _ ⟨y,Ne.symm h,rfl⟩⟩
  push Not at out
  obtain ⟨ι,fi,z,w,hz,ai,hw,hm,hb⟩ := eq_pos_convex_span_of_mem_convexHull out
  have hd : Fintype.card ι ≤ r + 1 := by
    apply ai.card_le_finrank_succ.trans
    apply Nat.add_le_add_right
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_pi]; exact hj)
  have ht (i : ι) : ∃ y, y ≠ x ∧ emb (u y) = z i := hz (Set.mem_range_self i)
  choose y hy he using ht
  let U : X → J → ℤ := fun v j => u v j
  have hdv (i : ι) (j : J) : ∃ t : ℤ, U (y i) j = U x j + (r:ℤ)*t := by
    have h : (U x j : ZMod r) = (U (y i) j : ZMod r) := by simpa [U] using same x (y i) j
    obtain ⟨t,h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    exact ⟨t,by linarith⟩
  choose v hv using hdv
  have hne (i : ι) : U (y i) ≠ U x := by
    intro eq
    apply hy i
    apply inj
    funext j
    exact_mod_cast (show (u (y i) j : ℤ) = u x j from congrFun eq j)
  have hreal (i : ι) (j : J) : ((U (y i) j):ℝ) = z i j := by
    rw [← he]; simp [U,emb]
  have hsum (j : J) : ∑ i, w i * (U (y i) j:ℝ) = (U x j:ℝ) := by
    have heq := congrFun hb j
    simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,emb] using
      (show ∑ i, w i * (U (y i) j:ℝ) = (U x j:ℝ) by
        simp only [hreal,U,Int.cast_natCast]
        simpa only [sum_apply,Pi.smul_apply,smul_eq_mul,emb] using heq)
  obtain ⟨a,b,t,hn,h0,h1,ht0,ht1,hminus,hplus⟩ :=
    symmetric_step r hr hd (U x) (fun i => U (y i)) v hne hv w (fun i => (hw i).le) hm hsum
  apply False.elim
  apply hn
  apply ir
  · have ha := hp (mem x) (mem (y a)) (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)
    convert ha using 1
    funext j
    simpa [U,emb] using hplus j
  · have hzP (i : ι) (_ : i ∈ univ) : z i ∈ P := he i ▸ mem (y i)
    have ha := hp.sum_mem (fun i _ => h0 i) h1 hzP
    convert ha using 1
    funext j
    have hh := hminus j
    simp only [hreal] at hh
    simpa [U,emb,sum_apply] using hh

theorem residue_strict (P : Set (J → ℝ)) (hp : Convex ℝ P) (u : X → J → ℕ)
    (inj : Function.Injective u) (mem : ∀ x, emb (u x) ∈ P)
    (ir : ∀ x, NoStep P (emb (u x))) (r : ℕ) (hr : 1 ≤ r)
    (hj : Fintype.card J ≤ r)
    (same : ∀ x y i, (u x i : ZMod r) = (u y i : ZMod r)) : strict u := by
  exact fun x => residue_point P hp u inj mem x (ir x) r hr hj same

theorem irred_count {I : Type} [Fintype I] [DecidableEq I] {q : I → ℕ} {H : ℕ} {C : ℝ}
    (ha : Andrews (Fintype.card I+1) C) (P : Set (Option I → ℝ)) (hp : Convex ℝ P)
    (u : X → Option I → ℕ) (inj : Function.Injective u)
    (mem : ∀ x, emb (u x) ∈ P) (ir : ∀ x, NoStep P (emb (u x)))
    (bd : ∀ x i, u x i < sides q H i) (s : Finset I) :
    (Fintype.card X:ℝ) ≤ ((Fintype.card I:ℝ)+1)^(Fintype.card I+1) * (C*cost q H s) := by
  classical
  let d := Fintype.card I+1
  letI : NeZero d := ⟨Nat.succ_ne_zero _⟩
  let f : X → Option I → ZMod d := fun x i => u x i
  have hcard : (Fintype.card (Option I → ZMod d):ℝ) =
      ((Fintype.card I:ℝ)+1)^(Fintype.card I+1) := by
    rw [Fintype.card_fun,Fintype.card_option,ZMod.card]; simp [d]
  rw [← hcard,← card_univ (α:=X)]
  apply slice univ f
  intro c
  let T := univ.filter (fun x => f x = c)
  change (T.card:ℝ) ≤ _
  rw [← Fintype.card_coe]
  apply layer_count ha (fun x : ↥T => u x.val) (fun x => bd x.val)
  apply residue_strict P hp _ (fun _ _ h => Subtype.ext (inj h)) (fun x => mem _) (fun x => ir _) d
    (Nat.succ_pos _) (by rw [Fintype.card_option])
  intro x y i
  exact congrFun ((mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm) i
end Grid
