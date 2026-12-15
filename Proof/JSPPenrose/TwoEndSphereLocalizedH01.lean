import JSPPenrose.TwoEndOrthogonalCutChart

import JSPPenrose.ArtificialSphereShear
import JSPPenrose.SmoothChartCompactLocalization
import JSPPenrose.IntrinsicDirichletCoordinates
import JSPPenrose.CoordinateVolumeFormula

/-! Localization of the intrinsic energy space on either artificial Dirichlet face of a prepared two-ended cut. -/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection FixedProfileJet OuterAtlas ChartComparison

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance twoEndSphereH01MeasurableSpace : MeasurableSpace M := borel M
local instance twoEndSphereH01BorelSpace : BorelSpace M := ⟨rfl⟩

theorem prepared_two_end_localized_H01_map (seed data : SmoothInitialData M) (c b : SmoothCoordinateChart M)
    (r₁ r₂ rate : ℝ) (geometry : PreparedHeightGeometry seed c b r₁ r₂ rate)
    (R T : ℝ) (hR : 0 < R) (hT : 0 < T) (largeR : r₁ ≤ R) (largeT : r₂ ≤ T) :
    let D := twoEndTruncation c b R T
    let domain := interior D
    ∀ hdomainCompact : IsCompact (closure domain), ∀ p ∈ frontier D,
    ∃ chart : SmoothCoordinateChart M, ∃ localRadius > (0 : ℝ),
      p ∈ chart.chart.source ∧ chart.chart p = 0 ∧
      closedBall (0 : SpatialPoint) localRadius ⊆ chart.chart.target ∧
      (∀ y ∈ chart.chart.source, y ∈ domain ↔ 0 < chart.chart y 0) ∧
      (∀ i j : SpatialIndex, ¬(i = 0 ↔ j = 0) → ∀ y ∈ closedBall (0 : SpatialPoint) localRadius,
         y 0 = 0 → (chart.metricInCoordinates data y)⁻¹ i j = 0) ∧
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
  intro D domain hdomainCompact p hp
  obtain ⟨chart,localRadius,hlocalRadius,hcenterSource,hcenterZero,htarget,faces,hmixed⟩ :=
    prepared_two_end_orthogonal_boundary_chart seed data c b r₁ r₂ rate geometry R T hR hT largeR largeT p hp
  have hside (y : M) (hy : y ∈ chart.chart.source) : y ∈ domain ↔ 0 < chart.chart y 0 := (faces y hy).1
  have hhalfTarget : closedBall (0 : SpatialPoint) (localRadius / 2) ⊆ chart.chart.target :=
    (closedBall_subset_closedBall (by linarith)).trans htarget
  obtain ⟨cutoff, hcutoff, hsupport, hsource, hcoordinateSupport, hone, hrange⟩ :=
    chart.exists_compact_chart_cutoff 0 (localRadius / 4) (localRadius / 2)
      (by linarith) (by linarith) hhalfTarget
  have hinterior (point : M) (_ : point ∈ chart.chart.source) : (𝓡∂ 3).IsInteriorPoint point := geometry.interior point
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
    hside, hmixed, cutoff, hcutoff, hsupport, hsource,
    hcoordinateSupport, hone, hrange, inverse, hinverse,
    (by intro point hpoint; exact hinverseEq (htarget hpoint)), measureBound, hmeasureBound,
    hdomination, localGraph, hgenerators, hdirichlet, hvalue⟩

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
