import Minkowski.Weak
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
open scoped Pointwise
namespace Minkowski
variable {ι : Type*} [Fintype ι] {P : Set (Set (Vec ι))}
noncomputable def adim (C : Set (Vec ι)) :=
  Module.finrank ℝ (Submodule.span ℝ (C - C))

def LowTest (P : Set (Set (Vec ι))) :=
  ∀ I ∈ P, ∀ J ∈ P, adim I ≤ 1 → adim I + adim J < Fintype.card ι → Tiled P (I + J)

theorem adim_bound {C : Set (Vec ι)} {L : Submodule ℝ (Vec ι)}
    (h : ∀ x ∈ C, ∀ y ∈ C, x-y ∈ L) : adim C ≤ Module.finrank ℝ L := by
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact h x hx y hy

theorem adim_point (v : Vec ι) : adim {v} = 0 := by
  simp [adim]

def kernel (a : Vec ι) : Submodule ℝ (Vec ι) where
  carrier := Wall a
  zero_mem' := by change lin a 0 = 0; simp [lin]
  add_mem' := by intro x y hx hy; exact (lin_add a x y).trans (by rw [show lin a x = 0 from hx,show lin a y = 0 from hy,add_zero])
  smul_mem' := by intro t x hx; exact (lin_scale a x t).trans (by rw [show lin a x = 0 from hx,mul_zero])

theorem kernel_lt {a : Vec ι} (nz : ∃ w, lin a w ≠ 0) :
    Module.finrank ℝ (kernel a) < Fintype.card ι := by
  rw [← Module.finrank_pi ℝ (ι:=ι)]
  apply Submodule.finrank_lt
  obtain ⟨w,h⟩ := nz
  intro e
  exact h (show w ∈ kernel a by rw [e]; trivial)

theorem low_weak (t : LowTest P) (dim : 0 < Fintype.card ι) : Weak P := by
  constructor
  · intro x hx y hy
    have h := t {x} hx {y} hy (by simp [adim_point]) (by simpa [adim_point] using dim)
    rwa [Set.singleton_add_singleton,point] at h
  · intro v hv C hc a nz b h
    have r : adim C ≤ Module.finrank ℝ (kernel a) :=
      adim_bound (fun x hx y hy => (lin_sub a x y).trans (by rw [h x hx,h y hy,sub_self]))
    exact t _ hv _ hc (by simp [adim_point]) (by simpa [adim_point] using r.trans_lt (kernel_lt nz))
  · intro I hi J hj a d nz z si L miss zero sj
    have ne : d ≠ 0 := fun e => miss (e.symm ▸ L.zero_mem)
    have r : adim I ≤ 1 := (adim_bound (L:=Submodule.span ℝ {d})
      (fun x hx y hy => Submodule.sub_mem _ (si hx) (si hy))).trans (finrank_span_singleton ne).le
    have s : adim J ≤ Module.finrank ℝ L := adim_bound (fun x hx y hy => L.sub_mem (sj hx) (sj hy))
    have lt : L < kernel a := lt_of_le_not_ge (fun _ hx => zero _ hx) (fun h => miss (h z))
    have u := Submodule.finrank_lt_finrank_of_lt lt
    have w := kernel_lt nz
    exact t _ hi _ hj r (by omega)

theorem dimension_test [LinearOrder ι] (F : Frame P) (H : Geometry P) (sum : SumFacets P)
    (dim : 0 < Fintype.card ι) : LowTest P ↔ GroupProperty P :=
  ⟨fun t => (automatic_negation F H).mp (weak_to_add F (low_weak t dim) H sum),
   fun g I hi J hj _ _ => g.2.2 I hi J hj⟩
end Minkowski
