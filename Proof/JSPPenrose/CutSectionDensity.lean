import JSPPenrose.CutSection
import JSPPenrose.WallExteriorInteriorChart
import JSPPenrose.LocalCoordinateVolumeFormula

/-! Pulling back volume on positive-side chart neighborhoods. -/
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

local instance (priority := 3000) outsideMeasurable (P : Section X) :
    MeasurableSpace P.Outside := borel P.Outside

local instance (priority := 3000) outsideBorel (P : Section X) : BorelSpace P.Outside := ⟨rfl⟩

def chart (y : P.Outside) := positiveSmoothChart P.f P.smooth P.side P.reg y

def base (y : P.Outside) := positiveCoordinates P.f P.smooth y

theorem mem_chart (hy : 0 < P.f y.val) : y ∈ (P.chart y).chart.source :=
  positiveCoordinates_mem_source P.f P.smooth P.side y hy

theorem volume_local (d : SmoothInitialData X) (y : P.Outside)
    (ha : MeasurableSet a) (hu : a ⊆ (P.chart y).chart.source) :
    (P.data d).volume a = d.volume (Subtype.val '' a) := by
  let c := (P.chart y).chart
  let k := (P.base y).chart
  let z := c '' a
  have hz : MeasurableSet z := by
    let h : c.target → P.Outside := fun x => c.symm x.val
    have hc : Continuous h := continuousOn_iff_continuous_domRestrict.mp c.continuousOn_invFun
    have he : z = Subtype.val '' (h ⁻¹' a) := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨c x,c.map_source (hu hx)⟩,show c.symm (c x) ∈ a by rwa [c.left_inv (hu hx)],rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨h x,hx,c.right_inv x.property⟩
    rw [he]
    exact (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image.mpr
      (ha.preimage hc.measurable)
  have ht : z ⊆ c.target := image_subset_iff.mpr (fun _ hx => c.map_source (hu hx))
  have ha' : c.symm '' z = a := by
    ext x
    constructor
    · rintro ⟨p,⟨u,hu',rfl⟩,rfl⟩
      rwa [c.left_inv (hu hu')]
    · intro hx
      exact ⟨c x,⟨x,hx,rfl⟩,c.left_inv (hu hx)⟩
  have hb' : k.symm '' z = Subtype.val '' a := by
    rw [← ha', Set.image_image (g := (Subtype.val : P.Outside → X))]
    exact Set.image_congr (fun p hp => (positiveChartInverse_val P.f P.smooth y
      (coordinate := p) (ht hp)).symm)
  have hs (x) (hx : x ∈ c.source) : (𝓡∂ 3).IsInteriorPoint x :=
    (P.positive x).mpr hx.2
  have hs' (x) (hx : x ∈ k.source) : (𝓡∂ 3).IsInteriorPoint x :=
    P.side.pos ⟨x,le_of_lt hx.2⟩ hx.2
  rw [← hb', ← ha', (P.chart y).volume_image_inverse (P.data d) hs hz ht,
    (P.base y).volume_image_inverse d hs' hz ht]
  apply setLIntegral_congr_fun hz
  intro p hp
  dsimp only [SmoothCoordinateChart.volumeDensity]
  rw [show (P.chart y).metricInCoordinates (P.data d) p =
    (P.base y).metricInCoordinates d p from
    (positiveSmoothChart_coordinate_germs P.f P.smooth P.side P.reg y d P.level (ht hp)).1.eq_of_nhds]

end Section
end Robinson.Cuts

end JSPPenrose.FixedProfileJet.ExhaustionData
