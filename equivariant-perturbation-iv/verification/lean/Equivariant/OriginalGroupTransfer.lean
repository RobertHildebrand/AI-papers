import Equivariant.GroupFacetCriterion
import Equivariant.PeriodicQuotient

namespace Equivariant

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Original-group validity: the finite sum is prescribed modulo the
kernel of φ. Competitors are arbitrary functions on G. -/
def OriginalValid (φ : G →+ H) (f : G) (u : G → ℝ) : Prop :=
  (∀ x, 0 ≤ u x) ∧ ∀ xs : List G, φ xs.sum=φ f → 1 ≤ groupEvaluation xs u

def OriginalMinimal (φ : G →+ H) (f : G) (u : G → ℝ) : Prop :=
  OriginalValid φ f u ∧ ∀ v, OriginalValid φ f v → (∀ x, v x ≤ u x) → v=u

def OriginalTightInclusion (φ : G →+ H) (f : G) (u v : G → ℝ) : Prop :=
  ∀ xs : List G, φ xs.sum=φ f → groupEvaluation xs u=1 → groupEvaluation xs v=1

def OriginalFacet (φ : G →+ H) (f : G) (u : G → ℝ) : Prop :=
  OriginalValid φ f u ∧ ∀ v, OriginalValid φ f v → OriginalTightInclusion φ f u v → v=u

/-- Lists and the manuscript's finitely supported integer vectors define
exactly the same original-group validity predicate. -/
theorem original_valid_finsupp_iff (φ : G →+ H) (f : G) (u : G → ℝ) :
    OriginalValid φ f u ↔ (∀ x, 0 ≤ u x) ∧
      ∀ y : G →₀ ℕ, φ (y.sum (fun x n => n • x))=φ f →
        1 ≤ y.sum (fun x n => (n:ℝ)*u x) := by
  constructor
  · rintro ⟨hn,hv⟩
    refine ⟨hn,?_⟩
    intro y hy
    obtain ⟨xs,hs,he⟩ := finsupp_list_representation y
    rw [←he u]
    exact hv xs (by rw [hs]; exact hy)
  · rintro ⟨hn,hv⟩
    refine ⟨hn,?_⟩
    intro xs hs
    obtain ⟨y,hy,he⟩ := list_finsupp_representation xs
    rw [he u]
    exact hv y (by rw [←hy]; exact hs)

lemma original_plane_valid_iff (f : Point) (u : Point → ℝ) :
    OriginalValid torusProjection f u ↔ PeriodicGroupValid f u := by
  simp only [OriginalValid,PeriodicGroupValid,torusProjection_eq_iff]

lemma original_valid_pullback_iff (φ : G →+ H) (hφ : Function.Surjective φ)
    (f : G) (π : H → ℝ) : OriginalValid φ f (π ∘ φ) ↔ GroupValid (φ f) π := by
  classical
  let r : H → G := fun t => Classical.choose (hφ t)
  have hr : ∀ t, φ (r t)=t := fun t => Classical.choose_spec (hφ t)
  constructor
  · rintro ⟨hn,hv⟩
    refine ⟨fun t => by simpa only [Function.comp_apply,hr] using hn (r t),?_⟩
    intro xs hs
    have hm : (xs.map r).map φ=xs := by simp [List.map_map,Function.comp_def,hr]
    have hs' : φ (xs.map r).sum=φ f := by rw [map_list_sum,hm,hs]
    have he := hv (xs.map r) hs'
    rw [←groupEvaluation_map,hm] at he
    exact he
  · rintro ⟨hn,hv⟩
    refine ⟨fun x => hn _,?_⟩
    intro xs hs
    have he := hv (xs.map φ) (by rw [←map_list_sum,hs])
    simpa only [groupEvaluation_map] using he

/-- Tight complementary pairs force every original-group competitor to
be constant on quotient fibers; no regularity or minimality is assumed. -/
theorem original_tight_competitor_fibers (φ : G →+ H) (f : G)
    (π : H → ℝ) (hπ : SymmetricProfile (φ f) π) (v : G → ℝ)
    (ht : OriginalTightInclusion φ f (π ∘ φ) v) :
    ∀ x y, φ x=φ y → v x=v y := by
  intro x y hxy
  have hx : φ ([x,f-x] : List G).sum=φ f := by simp
  have hy : φ ([y,f-x] : List G).sum=φ f := by simp [map_add,map_sub,←hxy]
  have htx : groupEvaluation [x,f-x] (π ∘ φ)=1 := by
    simpa [groupEvaluation_eq_sum,map_sub] using hπ (φ x)
  have hty : groupEvaluation [y,f-x] (π ∘ φ)=1 := by
    simpa [groupEvaluation_eq_sum,map_sub,←hxy] using hπ (φ x)
  have h1 := ht _ hx htx
  have h2 := ht _ hy hty
  simp only [groupEvaluation_eq_sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h1 h2
  linarith

lemma exists_descent_of_fibers (φ : G →+ H) (hφ : Function.Surjective φ)
    (v : G → ℝ) (hv : ∀ x y, φ x=φ y → v x=v y) :
    ∃ ψ : H → ℝ, ψ ∘ φ=v := by
  classical
  let r : H → G := fun t => Classical.choose (hφ t)
  have hr : ∀ t, φ (r t)=t := fun t => Classical.choose_spec (hφ t)
  exact ⟨v ∘ r,funext (fun x => hv _ x (hr _))⟩

lemma original_tight_pullback_iff (φ : G →+ H) (hφ : Function.Surjective φ)
    (f : G) (π ψ : H → ℝ) :
    OriginalTightInclusion φ f (π ∘ φ) (ψ ∘ φ) ↔
    (∀ xs : List H, xs.sum=φ f → groupEvaluation xs π=1 → groupEvaluation xs ψ=1) := by
  classical
  let r : H → G := fun t => Classical.choose (hφ t)
  have hr : ∀ t, φ (r t)=t := fun t => Classical.choose_spec (hφ t)
  constructor
  · intro ht xs hs he
    have hm : (xs.map r).map φ=xs := by simp [List.map_map,Function.comp_def,hr]
    have hv := ht (xs.map r) (by rw [map_list_sum,hm,hs])
      (by rw [←groupEvaluation_map,hm]; exact he)
    rwa [←groupEvaluation_map,hm] at hv
  · intro ht xs hs he
    have hv := ht (xs.map φ) (by rw [←map_list_sum,hs])
      (by rw [groupEvaluation_map]; exact he)
    simpa only [groupEvaluation_map] using hv

theorem original_facet_iff (φ : G →+ H) (hφ : Function.Surjective φ)
    (f : G) (π : H → ℝ) (hπ : MinimalProfile (φ f) π) :
    OriginalFacet φ f (π ∘ φ) ↔ GroupFacet (φ f) π := by
  constructor
  · rintro ⟨hv,ht⟩
    refine ⟨(original_valid_pullback_iff φ hφ f π).mp hv,?_⟩
    intro ψ hψ hs
    have he := ht (ψ ∘ φ) ((original_valid_pullback_iff φ hφ f ψ).mpr hψ)
      ((original_tight_pullback_iff φ hφ f π ψ).mpr hs)
    funext t
    obtain ⟨x,rfl⟩ := hφ t
    exact congrFun he x
  · rintro ⟨hv,ht⟩
    refine ⟨(original_valid_pullback_iff φ hφ f π).mpr hv,?_⟩
    intro v hv hs
    obtain ⟨ψ,hψ⟩ := exists_descent_of_fibers φ hφ v
      (original_tight_competitor_fibers φ f π hπ.2 v hs)
    rw [←hψ] at hv hs ⊢
    have he := ht ψ ((original_valid_pullback_iff φ hφ f ψ).mp hv)
      ((original_tight_pullback_iff φ hφ f π ψ).mp hs)
    rw [he]

theorem original_extreme_iff (φ : G →+ H) (hφ : Function.Surjective φ)
    (f : G) (π : H → ℝ) (hπ : MinimalProfile (φ f) π) :
    MidpointExtreme (OriginalValid φ f) (π ∘ φ) ↔ MidpointExtreme (GroupValid (φ f)) π := by
  constructor
  · intro he a b ha hb hm
    have hm' : (a ∘ φ)+(b ∘ φ)=(π ∘ φ)+(π ∘ φ) := by
      funext x; exact congrFun hm (φ x)
    obtain ⟨h1,h2⟩ := he _ _ ((original_valid_pullback_iff φ hφ f a).mpr ha)
      ((original_valid_pullback_iff φ hφ f b).mpr hb) hm'
    constructor
    · funext t; obtain ⟨x,rfl⟩ := hφ t; exact congrFun h1 x
    · funext t; obtain ⟨x,rfl⟩ := hφ t; exact congrFun h2 x
  · intro he a b ha hb hm
    have ht : OriginalTightInclusion φ f (π ∘ φ) a ∧
        OriginalTightInclusion φ f (π ∘ φ) b := by
      have hboth : ∀ xs : List G, φ xs.sum=φ f → groupEvaluation xs (π ∘ φ)=1 →
          groupEvaluation xs a=1 ∧ groupEvaluation xs b=1 := by
        intro xs hs ht
        have h := congrArg (groupEvaluation xs) hm
        rw [map_add,map_add,ht] at h
        constructor <;> linarith [ha.2 xs hs,hb.2 xs hs]
      exact ⟨fun xs hs ht => (hboth xs hs ht).1,fun xs hs ht => (hboth xs hs ht).2⟩
    obtain ⟨A,hA⟩ := exists_descent_of_fibers φ hφ a
      (original_tight_competitor_fibers φ f π hπ.2 a ht.1)
    obtain ⟨B,hB⟩ := exists_descent_of_fibers φ hφ b
      (original_tight_competitor_fibers φ f π hπ.2 b ht.2)
    have hAB : A+B=π+π := by
      funext t
      obtain ⟨x,rfl⟩ := hφ t
      have h := congrFun hm x
      rw [←hA,←hB] at h
      exact h
    obtain ⟨heA,heB⟩ := he A B
      ((original_valid_pullback_iff φ hφ f A).mp (by rw [hA]; exact ha))
      ((original_valid_pullback_iff φ hφ f B).mp (by rw [hB]; exact hb)) hAB
    exact ⟨hA.symm.trans (by rw [heA]),hB.symm.trans (by rw [heB])⟩

end Equivariant
