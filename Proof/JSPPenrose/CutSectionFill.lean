import JSPPenrose.CutSection
import JSPPenrose.WallExteriorEnclosure

/-! Filling the complement of a retained exterior preserves the exterior and its topological frontier on the positive side. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Cuts
open AMOuter.Minimum WallExterior
open scoped Classical
variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d D : SmoothInitialData X} {e : AsymptoticEnd X}
attribute [local instance] AMOuter.Minimum.minMeasurable AMOuter.Minimum.minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace Section
variable (P : Section X)
variable {e' : AsymptoticEnd P.Outside} {a : Set P.Outside}
  {x : X} {y : P.Outside}

def fill (a : Set P.Outside) := filledRegion P.f a

theorem filled (a : Set P.Outside) (hy : 0 < P.f y.val) :
    y.val ∈ P.fill a ↔ y ∈ a :=
  point_mem_filledRegion_iff P.f a y hy

theorem compact_fill (ha : IsCompact a) : IsCompact (P.fill a) :=
  filledRegion_isCompact P.f ha P.compact

theorem filled' (ha : ((𝓡∂ 3).boundary P.Outside) ⊆ a) (y : P.Outside) :
    y.val ∈ P.fill a ↔ y ∈ a := by
  rcases lt_or_eq_of_le y.property with hy|hy
  · exact P.filled a hy
  · exact iff_of_true (Or.inl (show P.f y.val ≤ 0 from hy.ge))
      (ha ((P.boundary y).mpr hy.symm))

theorem complement (ha : ((𝓡∂ 3).boundary P.Outside) ⊆ a) :
    (P.fill a)ᶜ = Subtype.val '' (aᶜ : Set P.Outside) := by
  ext x
  constructor
  · intro hx
    have hh : 0 < P.f x := lt_of_not_ge (fun h => hx (Or.inl h))
    exact ⟨⟨x,hh.le⟩,fun hy => hx ((P.filled a (y := ⟨x,hh.le⟩) hh).mpr hy),rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact fun hx => hy ((P.filled' ha y).mp hx)

theorem frontier_fill (ha : ((𝓡∂ 3).boundary P.Outside) ⊆ a) (hc : IsClosed a) :
    frontier (P.fill a) = Subtype.val '' frontier a := by
  have hz : {x : P.Outside | P.f x.val = 0} ⊆ a :=
    fun y hy => ha ((P.boundary y).mpr hy)
  refine Subset.antisymm (frontier_filledRegion_subset P.f P.smooth hc Subset.rfl hz) ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨subset_closure ((P.filled' ha y).mpr (hc.frontier_subset hy)),fun h => hy.2 ?_⟩
  have he : (Subtype.val : P.Outside → X) ⁻¹' P.fill a = a := Set.ext (P.filled' ha)
  have hh := (continuous_subtype_val (p := fun z => 0 ≤ P.f z)).continuousAt
    (x := y) (mem_interior_iff_mem_nhds.mp h)
  exact mem_interior_iff_mem_nhds.mpr (he ▸ hh)

theorem outside_cut (p : Filled e') (y : p.cut.carrier) :
    0 < P.f y.val.val := (P.positive y.val).mp (p.domain.isInterior y)

def ambient (p : Filled e') : ClosedSurface X :=
  ambientClosedSurface P.f P.smooth P.side P.reg p.cut (P.outside_cut p)

theorem ambient_area (p : Filled e') :
    (P.ambient p).realArea d = p.area (P.data d) :=
  (ambientClosedSurface_realArea P.f P.smooth P.side P.reg p.cut (P.outside_cut p) d P.level).symm

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
