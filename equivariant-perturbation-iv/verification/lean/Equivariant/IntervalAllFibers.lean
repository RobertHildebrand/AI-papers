import Equivariant.IntervalConsequences
import Equivariant.RelativeInteriorSegments

namespace Equivariant

/-- The complete analytical conclusion for a segment in the first
projection: its profile vanishes, and the other two profiles are constant
on every fiber parallel to the segment, including boundary fibers.
The directional affine-hull premise remains explicit for geometric use. -/
theorem interval_zero_edge_all_fibers (interval : ConvexDomainIntervalLemma)
    (k : ℕ) (a b c : Space k → ℝ) (Ω : Set (Space k × Space k))
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c)
    (hconv : Convex ℝ Ω)
    (hadd : ∀ z ∈ Ω, a z.1+b z.2=c (z.1+z.2))
    (p d : Space k)
    (hp : p ∈ firstProjection Ω) (hpd : p+d ∈ firstProjection Ω)
    (hline : ∀ x ∈ firstProjection Ω, x-p ∈ Submodule.span ℝ ({d} : Set (Space k)))
    (hz : a p=0) (hzd : a (p+d)=0)
    (hflat : ∀ z ∈ Ω, ∀ v ∈ Submodule.span ℝ ({d} : Set (Space k)),
      ∀ w ∈ Submodule.span ℝ ({d} : Set (Space k)), (z.1+v,z.2+w) ∈ affineSpan ℝ Ω) :
    (∀ x ∈ firstProjection Ω, a x=0) ∧
    (∀ x ∈ secondProjection Ω, ∀ y ∈ secondProjection Ω,
      x-y ∈ Submodule.span ℝ ({d} : Set (Space k)) → b x=b y) ∧
    (∀ x ∈ sumProjection Ω, ∀ y ∈ sumProjection Ω,
      x-y ∈ Submodule.span ℝ ({d} : Set (Space k)) → c x=c y) := by
  let L := Submodule.span ℝ ({d} : Set (Space k))
  have hne : Ω.Nonempty := by obtain ⟨z,hz,_⟩ := hp; exact ⟨z,hz⟩
  obtain ⟨r,hr⟩ := Set.Nonempty.intrinsicInterior hconv hne
  have hslice (s : Space k × Space k) (hs : s ∈ Ω) (x : Space k)
      (hx : x ∈ firstProjection Ω) : x-s.1 ∈ L := by
    have h := L.sub_mem (hline x hx) (hline s.1 ⟨s,hs,rfl⟩)
    convert h using 1 <;> module
  have hanchored := fun s (hs : s ∈ intrinsicInterior ℝ Ω) =>
    interval_zero_edge_slices interval k a b c Ω ha hb hc hconv hadd d hflat
      s hs p hp hpd (hslice s (intrinsicInterior_subset hs) p hp) hz hzd
  refine ⟨?_,?_,?_⟩
  · obtain ⟨g,hga,_,_⟩ := interval k a b c Ω ha hb hc hconv hadd L hflat r hr
    have hgd := affineWith_zero_direction a _ g p d hga
      ⟨hp,hslice r (intrinsicInterior_subset hr) p hp⟩
      ⟨hpd,hslice r (intrinsicInterior_subset hr) (p+d) hpd⟩ hz hzd
    have he := affineWith_constant_slice a (firstProjection Ω) r.1 d g hga hgd
    intro x hx
    exact (he x hx p hp (hslice r (intrinsicInterior_subset hr) x hx)
      (hslice r (intrinsicInterior_subset hr) p hp)).trans hz
  · exact convex_projected_fibers hconv r hr (LinearMap.snd ℝ (Space k) (Space k)) L b hb
      (fun s hs => (hanchored s hs).1)
  · exact convex_projected_fibers hconv r hr
      (LinearMap.fst ℝ (Space k) (Space k)+LinearMap.snd ℝ (Space k) (Space k)) L c hc
      (fun s hs => (hanchored s hs).2)

end Equivariant
