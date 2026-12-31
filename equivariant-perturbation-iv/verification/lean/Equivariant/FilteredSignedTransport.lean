import Equivariant.SignedTriangleChart
import Equivariant.FilteredData

namespace Equivariant

/-- The reconstructed values retain every signed triangle identification.
Uniqueness handles the change of vertex labelling and the value sign. -/
theorem filtered_signed_transport (m q : ℕ) (hq : 0 < q) (s : ℝ)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i j k l : ℤ) (b c : Bool)
    (g : SignedMove) (hg : OnGrid q g.shift)
    (hmap : Set.MapsTo g.apply (triangle q i j b) (triangle q k l c))
    (u v : Point → ℝ) (H : FilteredData m q s u v)
    (he : ∀ x ∈ triangle q i j b, u (g.apply x)=g.sign*u x)
    (hc : HasCanonicalVertex (u ∘ trianglePoint q i j b)) :
    ∀ x ∈ triangle q i j b, v (g.apply x)=g.sign*v x := by
  obtain ⟨n,hn⟩ := signed_triangle_chart q hq i j k l b c g hg hmap
  have hsign : g.sign ≠ 0 := by rcases g.sign_cases with h | h <;> rw [h] <;> norm_num
  have hsource : Set.EqOn ((u ∘ trianglePoint q k l c) ∘ triangleSymmetry n)
      (fun x => g.sign*(u ∘ trianglePoint q i j b) x) standardTriangle := by
    intro x hx
    change u (trianglePoint q k l c (triangleSymmetry n x))=g.sign*u (trianglePoint q i j b x)
    rw [←hn,he _ (trianglePoint_mem q i j b x hx)]
  have hB := ((H.boundary k l c).symmetry n).congr_source hs hsource
  have hP := ((H.canonical k l c).symmetry n).congr_source hsource
  have hnew := filtered_canonical_unique (hc.mul g.sign hsign) hB
    ((H.boundary i j b).mul g.sign) hP ((H.canonical i j b).mul g.sign hsign)
  rintro x ⟨y,hy,rfl⟩
  have hval := hnew hy
  change v (trianglePoint q k l c (triangleSymmetry n y))=g.sign*v (trianglePoint q i j b y) at hval
  rw [←hn] at hval
  exact hval

end Equivariant
