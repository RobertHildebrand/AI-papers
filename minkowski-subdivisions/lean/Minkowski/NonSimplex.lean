import Minkowski.Applications
namespace Minkowski
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {P : Set (Set (Vec ι))}

omit [Fintype ι] [LinearOrder ι] in
theorem half_near {a b : ℝ} (bd : a = 0 ∨ a = 1 ∨ a = -1)
    (endpt : b = 0 ∨ b = a) : Near (a/2) b := by
  have aux (u : ℝ) (h : u = 0 ∨ u = 1) : Near (1/2) u := by
    intro n
    constructor
    · intro p
      have hn : (0:ℤ) < n := by exact_mod_cast (show (0:ℝ) < n by linarith)
      have q : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
      rcases h with rfl|rfl <;> linarith
    · intro p
      have hn : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
      have q : (n:ℝ) ≤ 0 := by exact_mod_cast (show n ≤ (0:ℤ) by omega)
      rcases h with rfl|rfl <;> linarith
  rcases bd with rfl|rfl|rfl
  · rcases endpt with rfl|rfl <;> simp [Near.refl]
  · exact aux _ endpt
  · have e := (aux (-b) (by rcases endpt with rfl|rfl <;> simp)).neg
    simpa [neg_div] using e

omit [LinearOrder ι] in
theorem unpaired {E : Set (Pair ι)} (m : Matching E) (dim : 2 < Fintype.card ι) :
    ∃ i j : ι, i ≠ j ∧ ∀ e ∈ E, e.touches i → ¬e.touches j := by
  obtain ⟨i,j,k,ij,ik,jk⟩ := Fintype.two_lt_card_iff.mp dim
  by_cases h : ∃ e ∈ E, e.touches i ∧ e.touches j
  · obtain ⟨e,he,ei,ej⟩ := h
    refine ⟨i,k,ik,fun f hf fi fk => ?_⟩
    have eq := m.disjoint _ he _ hf i ei fi
    subst f
    unfold Pair.touches at ei ej fk
    grind
  · exact ⟨i,j,ij,fun e he ei ej => h ⟨e,he,ei,ej⟩⟩

omit [Fintype ι] in
theorem square_point {E : Set (Pair ι)} (m : Matching E) {i j : ι} (ij : i ≠ j)
    (apart : ∀ e ∈ E, e.touches i → ¬e.touches j) (p q : ℝ)
    (hp : p = 0 ∨ p = 1) (hq : q = 0 ∨ q = 1) :
    spike i p + spike j q ∈ Box E (spike i (1/2) + spike j (1/2)) := by
  constructor
  · intro l
    by_cases a : l = i
    · simpa [spike,a,ij] using half_near (a:=1) (Or.inr (Or.inl rfl)) hp
    by_cases b : l = j
    · simpa [spike,b,ij.symm] using half_near (a:=1) (Or.inr (Or.inl rfl)) hq
    simp [spike,a,b,Near.refl]
  · intro e he
    have ne := m.distinct _ he
    have ht := apart e he
    unfold Pair.touches at ht
    by_cases a : e.i = i
    · have f : e.j ≠ i := by grind
      have g : e.i ≠ j := by grind
      have k : e.j ≠ j := by grind
      simpa [Pair.val,spike,a,f,g,k,ij] using half_near (a:=1) (Or.inr (Or.inl rfl)) hp
    by_cases b : e.i = j
    · have f : e.j ≠ i := by grind
      have k : e.j ≠ j := by grind
      simpa [Pair.val,spike,b,f,k,ij.symm] using half_near (a:=1) (Or.inr (Or.inl rfl)) hq
    have aux (t : ℝ) (ht : t = 0 ∨ t = 1) : Near (0-e.s*(1/2)) (0-e.s*t) := by
      rw [show 0-e.s*(1/2) = -e.s/2 by ring]
      apply half_near
      · rcases m.sign e he with s|s <;> simp [s]
      · rcases ht with rfl|rfl <;> simp
    by_cases c : e.j = i
    · simpa [Pair.val,spike,a,b,c,ij] using aux p hp
    by_cases d : e.j = j
    · simpa [Pair.val,spike,a,b,d,ij.symm] using aux q hq
    simp [Pair.val,spike,a,b,c,d,Near.refl]

theorem not_simplicial (F : Frame P) (H : Geometry P) (A : AddClosed P)
    (dim : 2 < Fintype.card ι) : ¬ Simplicial P := by
  intro tri
  have G := F.grid A
  obtain ⟨E,m,eq⟩ := (classification F H).mp A
  obtain ⟨i,j,ij,apart⟩ := unpaired m dim
  let x := spike i (1/2) + spike j (1/2)
  let K := Box E x
  let z := spike i 1 + spike j 1
  have hk : K ∈ P := by rw [eq]; exact ⟨x,rfl⟩
  have zk : z ∈ K := square_point m ij apart 1 1 (Or.inr rfl) (Or.inr rfl)
  have zero (l : ι) : spike l 0 = (0 : Vec ι) := by funext t; simp [spike]
  have ok : (0 : Vec ι) ∈ K := by
    have e := square_point m ij apart 0 0 (Or.inl rfl) (Or.inl rfl)
    rwa [zero,zero,add_zero] at e
  have one (l : ι) : spike l 1 ∈ vertices P := by simpa using F.intSpike A l 1
  have sub : ({0,z} : Set (Vec ι)) ⊆ K ∩ vertices P := by
    rintro y (rfl|rfl)
    · exact ⟨ok,(F.group A).1⟩
    · exact ⟨zk,add_vertices A _ (one i) _ (one j)⟩
  have d := tri K hk {0,z} sub ⟨0,Or.inl rfl⟩
  have mid : mix 0 z (1/2) = x := by
    funext l
    simp [mix,z,x,spike]
  have hx : Hull {0,z} x := mid ▸ (show Hull {0,z} (mix 0 z (1/2)) from
    .combine (.base (Or.inl rfl)) (.base (Or.inr rfl)) (by norm_num) (by norm_num))
  have ik : spike i 1 ∈ K := by
    have h := square_point m ij apart 1 0 (Or.inr rfl) (Or.inl rfl)
    rwa [zero,add_zero] at h
  have inc : K ⊆ {y | Hull {0,z} y} := by
    rw [eq] at d
    obtain ⟨w,hw⟩ := d
    rw [← hw]
    apply box_sub
    rw [hw]; exact hx
  have diag (y : Vec ι) (hy : Hull {0,z} y) : y i = y j := by
    induction hy with
    | base h =>
      rcases h with rfl|rfl
      · rfl
      · simp [z,spike,ij,ij.symm]
    | combine _ _ _ _ h k => simp [mix,h,k]
  have bad := diag _ (inc ik)
  simp [spike,ij.symm] at bad

theorem obstruction (F : Frame P) (H : Geometry P) (fin : FiniteFaces P)
    (gen : GeneratedExt P) (tri : Simplicial P) (dim : 2 < Fintype.card ι) :
    ¬VertexTest P := fun vt =>
  not_simplicial F H ((triangulation F H fin gen tri).mpr vt).2.2 dim tri
end Minkowski
