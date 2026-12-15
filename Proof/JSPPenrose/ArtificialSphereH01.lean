module

public import JSPPenrose.ArtificialSphereShear
public import JSPPenrose.SmoothChartCompactLocalization
public import JSPPenrose.IntrinsicDirichletCoordinates
public import JSPPenrose.CoordinateVolumeFormula

/-!
The actual artificial truncation sphere has an orthogonalized smooth
chart, a compactly supported cutoff, a finite inverse-measure bound,
and the localized H01 graph of every intrinsic H1 element. All geometric
and measure hypotheses are supplied by the chart and metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance sphereH01MeasurableSpace : MeasurableSpace M := borel M
local instance sphereH01BorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_sphere_localized_H01_map
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (radius : ℝ) (hlarge : endChart.radius < radius)
    (center : SpatialPoint) (hcenter : ‖center‖ = radius)
    (hdomainCompact : IsCompact (closure (interior ((endChart.outerTail radius)ᶜ)))) :
    let domain := interior ((endChart.outerTail radius)ᶜ)
    ∃ chart : SmoothCoordinateChart M, ∃ localRadius : ℝ,
      0 < localRadius ∧
      endChart.chart.symm center ∈ chart.chart.source ∧
      chart.chart (endChart.chart.symm center) = 0 ∧
      closedBall (0 : SpatialPoint) localRadius ⊆ chart.chart.target ∧
      chart.chart.source ⊆ endChart.chart.source ∧
      (∀ point ∈ chart.chart.source, point ∈ domain ↔ 0 < chart.chart point 0) ∧
      (∀ point ∈ chart.chart.target, point 0 = 0 →
        (∀ row, row ≠ 0 → (chart.metricInCoordinates data point)⁻¹ row 0 = 0) ∧
        (∀ column, column ≠ 0 → (chart.metricInCoordinates data point)⁻¹ 0 column = 0)) ∧
      ∃ cutoff : M → ℝ,
      ∃ hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff,
      ∃ hsupport : HasCompactSupport cutoff,
      ∃ hsource : tsupport cutoff ⊆ chart.chart.source,
        chart.chart '' tsupport cutoff ⊆ closedBall (0 : SpatialPoint) (localRadius / 2) ∧
        (∀ point ∈ closedBall (0 : SpatialPoint) (localRadius / 4),
          cutoff (chart.chart.symm point) = 1) ∧
        (∀ point, cutoff point ∈ Icc (0 : ℝ) 1) ∧
        ∃ inverse : SpatialPoint → M, ∃ hinverse : Measurable inverse,
          EqOn inverse chart.chart.symm (closedBall (0 : SpatialPoint) localRadius) ∧
          ∃ measureBound : ℝ≥0∞, ∃ hmeasureBound : measureBound ≠ ⊤,
            Measure.map inverse (volume.restrict (closedBall (0 : SpatialPoint) localRadius)) ≤
              measureBound • data.volume ∧
            ∃ localGraph : IntrinsicH1 data domain hdomainCompact →L[ℝ]
                H1amb (ball (0 : SpatialPoint) localRadius ∩ upperHalfSpace 0),
              (∀ generator : EnergyGenerator data domain hdomainCompact,
                localGraph generator = restrictAmbientH1
                  (ball (0 : SpatialPoint) localRadius ∩ upperHalfSpace 0)
                  (interiorGeneratorGraph chart cutoff hcutoff hsupport hsource
                    (EnergyGenerator.toSmooth data hdomainCompact generator))) ∧
              (∀ function, localGraph function ∈
                H01 (ball (0 : SpatialPoint) localRadius ∩ upperHalfSpace 0)) ∧
              ∀ generator : EnergyGenerator data domain hdomainCompact,
                (localGraph generator 0 : SpatialPoint → ℝ)
                  =ᵐ[volume.restrict (ball (0 : SpatialPoint) localRadius ∩ upperHalfSpace 0)]
                    zeroExtendedScalar chart
                      (localizedScalar cutoff (EnergyGenerator.toSmooth data hdomainCompact generator)) := by
  dsimp only
  let domain := interior ((endChart.outerTail radius)ᶜ)
  obtain ⟨chart, localRadius, hlocalRadius, hcenterSource, hcenterZero, htarget,
      hchartSource, hside, _hface, hmixed⟩ :=
    ArtificialSphereCoordinates.exists_orthogonalized_sphere_chart data endChart radius hlarge center hcenter
  have hhalfTarget : closedBall (0 : SpatialPoint) (localRadius / 2) ⊆ chart.chart.target :=
    (closedBall_subset_closedBall (by linarith)).trans htarget
  obtain ⟨cutoff, hcutoff, hsupport, hsource, hcoordinateSupport, hone, hrange⟩ :=
    chart.exists_compact_chart_cutoff 0 (localRadius / 4) (localRadius / 2)
      (by linarith) (by linarith) hhalfTarget
  have hinterior (point : M) (hpoint : point ∈ chart.chart.source) :
      (𝓡∂ 3).IsInteriorPoint point := endChart.source_subset_interior (hchartSource hpoint)
  obtain ⟨inverse, hinverse, hinverseEq, measureBound, hmeasureBound, hdomination⟩ :=
    chart.exists_compact_inverse_domination data hinterior (closedBall 0 localRadius)
      (isCompact_closedBall _ _) ⟨0, mem_closedBall_self hlocalRadius.le⟩ htarget
  let region := ball (0 : SpatialPoint) localRadius ∩ upperHalfSpace (0 : SpatialIndex)
  have hregion : IsOpen region := isOpen_ball.inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hdomainSide : MapsTo chart.chart (domain ∩ tsupport cutoff) region := by
    intro point hpoint
    refine ⟨?_, (hside point (hsource hpoint.2)).mp hpoint.1⟩
    have hcompactPoint : chart.chart point ∈ closedBall (0 : SpatialPoint) (localRadius / 2) :=
      hcoordinateSupport (mem_image_of_mem _ hpoint.2)
    exact (closedBall_subset_ball (by linarith)) hcompactPoint
  have hfullSupport : chart.chart '' tsupport cutoff ⊆ closedBall (0 : SpatialPoint) localRadius :=
    hcoordinateSupport.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨localGraph, hgenerators, hdirichlet, _hweak, hvalue⟩ :=
    exists_localized_H01_map data hdomainCompact chart cutoff hcutoff hsupport hsource
      region hregion hdomainSide (closedBall 0 localRadius) (isCompact_closedBall _ _)
      ⟨0, mem_closedBall_self hlocalRadius.le⟩ htarget hfullSupport inverse hinverse
      (by intro point hpoint; exact hinverseEq (htarget hpoint)) measureBound hmeasureBound hdomination
  exact ⟨chart, localRadius, hlocalRadius, hcenterSource, hcenterZero, htarget,
    hchartSource, hside, hmixed, cutoff, hcutoff, hsupport, hsource,
    hcoordinateSupport, hone, hrange, inverse, hinverse,
    (by intro point hpoint; exact hinverseEq (htarget hpoint)), measureBound, hmeasureBound,
    hdomination, localGraph, hgenerators, hdirichlet, hvalue⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
