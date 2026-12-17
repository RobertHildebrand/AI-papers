import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
namespace Products
-- Pieces and demands are (volume, rate), in reverse order.
abbrev Piece := ℝ × ℝ
def vol (l : List Piece) := (l.map Prod.fst).sum
theorem vol_cons (x p : ℝ) (l : List Piece) : vol ((x,p)::l) = x + vol l := by simp [vol]

-- Machine entries are reserved tail lengths. Unused reservation can be idle.
inductive Run (t : ℝ) : ℝ → List ℝ → List Piece → Prop
| nil {y l} : Run t y l []
| cons {y l x p a b r s} (pos : 0 < x) (pick : l.Perm (a::r))
    (work : a + p*x ≤ b) (fits : b ≤ y)
    (next : Run t (y+x+t) (b::r) s) : Run t y l ((x,p)::s)

def flat (p : ℝ) (s : List Piece) := s.map fun z => (z.1,p)
theorem faster {s : List Piece} {t y p : ℝ} {l : List ℝ}
    (h : Run t y l s) (low : ∀ z ∈ s, p ≤ z.2) : Run t y l (flat p s) := by
  induction h with
  | nil => exact .nil
  | @cons y l x q a b r s hx pick work fits _ ih =>
    refine .cons hx pick ?_ fits (ih (fun z hz => low z (by simp [hz])))
    have he : p ≤ q := low (x,q) (by simp)
    linarith [mul_le_mul_of_nonneg_right he hx.le]

theorem relax {s : List Piece} {t y v : ℝ} {l : List ℝ}
    (h : Run t y l s) (le : y ≤ v) : Run t v l s := by
  induction h generalizing v with
  | nil => exact .nil
  | cons hx pick work fits _ ih =>
    exact .cons hx pick work (le_trans fits le) (ih (by linarith))

-- The consecutive sublots consumed for one product sum to its demand.
inductive Fills : List Piece → List Piece → Prop
| nil : Fills [] []
| whole {x p s d} (rest : Fills s d) : Fills ((x,p)::s) ((x,p)::d)
| part {x u p s d} (lt : x < u) (rest : Fills s ((u-x,p)::d)) :
    Fills ((x,p)::s) ((u,p)::d)

theorem positive {s : List Piece} {t y : ℝ} {l : List ℝ}
    (h : Run t y l s) : 0 ≤ vol s ∧ (s ≠ [] → 0 < vol s) := by
  induction h with
  | nil => simp [vol]
  | cons hx _ _ _ _ ih => rw [vol_cons]; constructor <;> intros <;> linarith [ih.1]

theorem vn (d : List Piece) (h : ∀ z ∈ d, 0 < z.1 ∧ z.2 ≤ p) : 0 ≤ vol d := by
  induction d with
  | nil => exact le_rfl
  | cons u d ih =>
    obtain ⟨a,b⟩ := u
    rw [vol_cons]
    exact add_nonneg (h (a,b) (by simp)).1.le (ih (fun z hz => h z (by simp [hz])))

theorem cut {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p)
    (s d : List Piece) (y : ℝ) (l : List ℝ)
    (run : Run t y l s) (uniform : ∀ z ∈ s, z.2 = p)
    (data : ∀ z ∈ d, 0 < z.1 ∧ z.2 ≤ p) (eq : vol s = vol d) :
    ∃ out, Run t y l out ∧ Fills out d ∧
      out.length + 1 ≤ s.length + d.length ∨ (out = [] ∧ s = [] ∧ d = []) := by
  suffices ∀ fuel : ℕ, s.length + d.length ≤ fuel → ∃ out, Run t y l out ∧ Fills out d ∧
      out.length + 1 ≤ s.length + d.length ∨ (out = [] ∧ s = [] ∧ d = []) from this _ le_rfl
  intro fuel
  induction fuel generalizing s d y l with
  | zero =>
    intro h; simp at h
    exact ⟨[],Or.inr ⟨rfl,h.1,h.2⟩⟩
  | succ fuel ih =>
   intro bound
   cases d with
   | nil =>
     have h : s = [] := by
       by_cases e : s = []
       · exact e
       · have hh := (positive run).2 e
         rw [eq] at hh; simp [vol] at hh
     exact ⟨[],Or.inr ⟨rfl,h,rfl⟩⟩
   | cons z d =>
     obtain ⟨u,q⟩ := z
     have hq := data (u,q) (by simp)
     change 0 < u ∧ q ≤ p at hq
     have hd : ∀ z ∈ d, 0 < z.1 ∧ z.2 ≤ p := fun z hz => data z (by simp [hz])
     rw [vol_cons] at eq
     cases run with
     | nil =>
       have h := vn d hd
       change (0:ℝ) = _ at eq
       linarith [hq.1]
     | @cons _ _ x r a b rest tail hx pick work fits next =>
       simp only [List.length_cons] at bound
       have rfl' : r = p := uniform (x,r) (by simp)
       subst r
       have ht' : ∀ v ∈ tail, v.2 = p := fun v hv => uniform v (by simp [hv])
       rw [vol_cons] at eq
       have wx : a+q*x ≤ b := by linarith [mul_le_mul_of_nonneg_right hq.2 hx.le]
       rcases lt_trichotomy x u with sm|same|lg
       · have data' : ∀ z ∈ (u-x,q)::d, 0 < z.1 ∧ z.2 ≤ p := by
           rintro z hz
           rcases List.mem_cons.mp hz with rfl|h
           · exact ⟨sub_pos.mpr sm,hq.2⟩
           · exact hd _ h
         obtain ⟨out,h⟩ := ih tail ((u-x,q)::d) _ _ next ht' data' (by rw [vol_cons]; linarith) (by simp; omega)
         rcases h with ⟨hr,hf,hl⟩|⟨_,_,e⟩
         · exact ⟨(x,q)::out,Or.inl ⟨.cons hx pick wx fits hr,.part sm hf,by simp at hl ⊢; omega⟩⟩
         · cases e
       · subst u
         obtain ⟨out,h⟩ := ih tail d _ _ next ht' hd (by linarith) (by omega)
         rcases h with ⟨hr,hf,hl⟩|⟨rfl,rfl,rfl⟩
         · exact ⟨(x,q)::out,Or.inl ⟨.cons hx pick wx fits hr,.whole hf,by simp; omega⟩⟩
         · exact ⟨[(x,q)],Or.inl ⟨.cons hx pick wx fits .nil,.whole .nil,by simp⟩⟩
       · let mid := a + p*u
         have fit : mid ≤ y := by unfold mid; linarith [mul_le_mul_of_nonneg_left lg.le hp]
         have nxt : Run t (y+u+t) (mid::rest) ((x-u,p)::tail) := by
           refine .cons (sub_pos.mpr lg) (.refl _) (b := b) ?_ (by linarith [hq.1]) (relax next (by linarith))
           unfold mid; linarith
         have unif : ∀ z ∈ (x-u,p)::tail, z.2 = p := by
           intro z hz
           rcases List.mem_cons.mp hz with rfl|hv
           · rfl
           · exact ht' _ hv
         obtain ⟨out,h⟩ := ih ((x-u,p)::tail) d _ _ nxt unif hd (by rw [vol_cons]; linarith) (by simp; omega)
         rcases h with ⟨hr,hf,hl⟩|⟨_,e,_⟩
         · have w : a+q*u ≤ mid := by unfold mid; linarith [mul_le_mul_of_nonneg_right hq.2 hq.1.le]
           exact ⟨(u,q)::out,Or.inl ⟨.cons hq.1 pick w fit hr,.whole hf,by simp at hl ⊢; omega⟩⟩
         · cases e
#print axioms cut
theorem upper {t p y : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p)
    {s d : List Piece} {l : List ℝ}
    (run : Run t y l s) (uniform : ∀ z ∈ s, z.2 = p)
    (data : ∀ z ∈ d, 0 < z.1 ∧ z.2 ≤ p) (eq : vol s = vol d) (ne : d ≠ []) :
    ∃ out, Run t y l out ∧ Fills out d ∧
      vol d + out.length*t + y ≤ vol s + s.length*t + y + (d.length-1:ℝ)*t := by
  obtain ⟨out,h⟩ := cut ht hp s d y l run uniform data eq
  rcases h with ⟨hr,hf,hl⟩|⟨_,_,e⟩
  · have hh : (out.length:ℝ)+1 ≤ s.length + (d.length:ℝ) := by exact_mod_cast hl
    exact ⟨out,hr,hf,by linarith [mul_le_mul_of_nonneg_right hh ht]⟩
  · exact False.elim (ne e)
#print axioms upper
#print axioms faster
end Products
