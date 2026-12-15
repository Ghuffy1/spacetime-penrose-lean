module

public import JSPPenrose.ArtificialSphereH01
public import JSPPenrose.ArtificialSphereInnerGraph
public import JSPPenrose.IntrinsicDomainInclusion

/-! The artificial sphere carries the original interior Dirichlet graph. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance profileSphereH01MeasurableSpace : MeasurableSpace M := borel M
local instance profileSphereH01BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_profile_sphere_H01_map
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)))
    (hinteriorCompact : IsCompact
      (closure (interior (endChart.outerTail radius)ᶜ ∩ (𝓡∂ 3).interior M))) :
    let domain := interior (endChart.outerTail radius)ᶜ ∩ (𝓡∂ 3).interior M
    ∃ chart : SmoothCoordinateChart M, ∃ localRadius > (0 : ℝ),
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) localRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source,
        point ∈ interior (endChart.outerTail radius)ᶜ ↔ 0 < chart.chart point 0) ∧
      (∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
        ∀ point ∈ closedBall (0 : SpatialPoint) localRadius, point (0 : SpatialIndex) = 0 →
          (chart.metricInCoordinates data point)⁻¹ row column = 0) ∧
      ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
        EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) localRadius) ∧
        ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
          Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) localRadius)) ≤
            measureBound • data.volume ∧
          ∃ localGraph : IntrinsicH1 data domain hinteriorCompact →L[ℝ]
              H1amb (openUpperHalfBall 0 0 localRadius),
            (∀ function, localGraph function ∈ H01 (openUpperHalfBall 0 0 localRadius)) ∧
            ∀ function, (localGraph function 0 : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall 0 0 (localRadius / 4))]
                (IntrinsicH1.valueMap data hinteriorCompact function : M → ℝ) ∘ chart.chart.symm := by
  let container := interior (endChart.outerTail radius)ᶜ
  let domain := container ∩ (𝓡∂ 3).interior M
  obtain ⟨chart, localRadius, hlocalRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
      _hcoordinateSupport, hone, _hrange, inverse, hinverse, hinverseEq, measureBound,
      hmeasureBound, hdomination, outerGraph, hgenerators, hdirichlet, _hgeneratorValue⟩ :=
    exists_sphere_localized_H01_map data endChart radius hlarge center hcenter hcompact
  let inclusion := IntrinsicH1.domainInclusion data hinteriorCompact hcompact
    (show domain ⊆ container from inter_subset_left)
  let localGraph := outerGraph.comp inclusion.toContinuousLinearMap
  have hgraph (function : IntrinsicH1 data domain hinteriorCompact) :
      localGraph function ∈ H01 (openUpperHalfBall 0 0 localRadius) := hdirichlet (inclusion function)
  have hvalue (function : IntrinsicH1 data domain hinteriorCompact) :
      (localGraph function 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall 0 0 (localRadius / 4))]
          (IntrinsicH1.valueMap data hinteriorCompact function : M → ℝ) ∘ chart.chart.symm := by
    have h := inner_graph_value_ae data hcompact chart localRadius (localRadius / 4)
      (by linarith) htarget cutoff hcutoff hsupport hsource
      (fun point hp => hone point (ball_subset_closedBall hp)) outerGraph hgenerators
      inverse hinverse hinverseEq measureBound hmeasureBound hdomination (inclusion function)
    simpa only [localGraph, ContinuousLinearMap.comp_apply, inclusion,
      IntrinsicH1.valueMap_domainInclusion, LinearIsometry.coe_toContinuousLinearMap,
      openUpperHalfBall] using h
  refine ⟨chart, localRadius, hlocalRadius, hcenterSource, hcenterZero, htarget, hchartSource,
    hside, ?_, inverse, hinverse, hinverseEq, measureBound, hmeasureBound, hdomination,
    localGraph, hgraph, hvalue⟩
  intro row column hcross point hp hface
  have h := hmixed point (htarget hp) hface
  by_cases hrow : row = 0
  · have hcolumn : column ≠ 0 := fun hc => hcross (by simp [hrow, hc])
    subst row
    exact h.2 column hcolumn
  · have hcolumn : column = 0 := by
      by_contra hc
      exact hcross (by simp [hrow, hc])
    subst column
    exact h.1 row hrow

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
