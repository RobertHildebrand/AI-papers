import Equivariant.Geometry
import Equivariant.SignedMove

namespace Equivariant

lemma OnGrid.add {q : ℕ} {x y : Point} (hx : OnGrid q x) (hy : OnGrid q y) : OnGrid q (x+y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  refine ⟨i+k,j+l,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add,Int.cast_add] <;> ring

lemma OnGrid.neg {q : ℕ} {x : Point} (hx : OnGrid q x) : OnGrid q (-x) := by
  obtain ⟨i,j,rfl⟩ := hx
  exact ⟨-i,-j,by ext <;> simp [neg_div]⟩

lemma OnGrid.sub {q : ℕ} {x y : Point} (hx : OnGrid q x) (hy : OnGrid q y) : OnGrid q (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma OnGrid.signed {q : ℕ} {x : Point} (hx : OnGrid q x) (s : ℝ) (hs : s=1 ∨ s= -1) :
    OnGrid q (s • x) := by
  rcases hs with rfl | rfl
  · simpa using hx
  · simpa using hx.neg

lemma SignedMove.grid_apply (g : SignedMove) {q : ℕ} (hg : OnGrid q g.shift)
    {x : Point} (hx : OnGrid q x) : OnGrid q (g.apply x) :=
  (hx.signed g.sign g.sign_cases).add hg

lemma SignedMove.grid_inverse_shift (g : SignedMove) {q : ℕ} (hg : OnGrid q g.shift) :
    OnGrid q g.inverse.shift := by
  change OnGrid q (-(g.sign • g.shift))
  exact (hg.signed g.sign g.sign_cases).neg

end Equivariant
