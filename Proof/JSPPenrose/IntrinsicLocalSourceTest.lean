module

public import JSPPenrose.CoordinateTestPairing
public import JSPPenrose.IntrinsicLocalSourceIdentity

/-!
The source term paired with an actual coordinate test. The inverse chart
preserves the restricted intrinsic measure after the coordinate measure
is pushed back. This supplies the measurable representative needed by
the exact local change-of-volume formula for arbitrary global L2 data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev

namespace JSPPenrose.SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance localSourceTestMeasurableSpace : MeasurableSpace M := borel M
local instance localSourceTestBorelSpace : BorelSpace M := ⟨rfl⟩

theorem aestronglyMeasurable_source_coordinate_pullback
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (source : Lp ℝ 2 data.volume) :
    AEStronglyMeasurable ((source : M → ℝ) ∘ chart.chart.symm) (chart.coordinateVolume data) := by
  classical
  let inverse : SpatialPoint → M := chart.chart.target.piecewise chart.chart.symm
    (fun _ => chart.chart.symm 0)
  have hinverse : Measurable inverse :=
    chart.chart.continuousOn_symm.measurable_piecewise continuousOn_const
      chart.chart.open_target.measurableSet
  have hcoordinate : AEMeasurable chart.chart (data.volume.restrict chart.chart.source) :=
    chart.chart.continuousOn.aemeasurable chart.chart.open_source.measurableSet
  have hcomposition : inverse ∘ chart.chart =ᵐ[data.volume.restrict chart.chart.source] id := by
    filter_upwards [ae_restrict_mem chart.chart.open_source.measurableSet] with point hpoint
    change inverse (chart.chart point) = point
    rw [show inverse (chart.chart point) = chart.chart.symm (chart.chart point) from
      piecewise_eq_of_mem _ _ _ (chart.chart.map_source hpoint), chart.chart.left_inv hpoint]
  have hmap : Measure.map inverse (chart.coordinateVolume data) =
      data.volume.restrict chart.chart.source := by
    rw [coordinateVolume, AEMeasurable.map_map_of_aemeasurable hinverse.aemeasurable hcoordinate,
      Measure.map_congr hcomposition, Measure.map_id]
  have hquasi : QuasiMeasurePreserving inverse (chart.coordinateVolume data) data.volume := by
    refine ⟨hinverse.aemeasurable, ?_⟩
    rw [hmap]
    exact Measure.restrict_le_self.absolutelyContinuous
  have htarget : ∀ᵐ point ∂chart.coordinateVolume data, point ∈ chart.chart.target := by
    rw [chart.coordinateVolume_eq data hinterior]
    exact ae_restrict_mem chart.chart.open_target.measurableSet
  apply (Lp.memLp source).aestronglyMeasurable.comp_quasiMeasurePreserving hquasi |>.congr
  filter_upwards [htarget] with point hpoint
  change source (inverse point) = source (chart.chart.symm point)
  rw [show inverse point = chart.chart.symm point from piecewise_eq_of_mem _ _ _ hpoint]

theorem source_inner_coordinateTest
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (base : SpatialPoint) (radius : ℝ) (htarget : closedBall base radius ⊆ chart.chart.target)
    (source : Lp ℝ 2 data.volume)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball base radius)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    inner ℝ source (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact
      ((show ManifoldMixedGraph.EnergyGenerator data domain hcompact from
          chart.coordinateTestGenerator test htest hsupport
            (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain) :
              ManifoldMixedGraph.IntrinsicH1 data domain hcompact)) =
      ∫ point in ball base radius, chart.volumeDensity data point *
        source (chart.chart.symm point) * test point := by
  let generator : ManifoldMixedGraph.EnergyGenerator data domain hcompact :=
    chart.coordinateTestGenerator test htest hsupport
      (htestBall.trans (ball_subset_closedBall.trans htarget)) hdomain
  change inner ℝ source (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact generator) = _
  rw [ManifoldMixedGraph.IntrinsicH1.valueMap_coe, L2.inner_def]
  calc
    (∫ point, inner ℝ (source point)
        (ManifoldMixedGraph.EnergyGenerator.valueLp data hcompact generator point) ∂data.volume) =
      ∫ point, source point * chart.coordinateTestLift test point ∂data.volume := by
      apply integral_congr_ae
      filter_upwards [ManifoldMixedGraph.EnergyGenerator.valueLp_ae data hcompact generator]
        with point hpoint
      rw [hpoint, Real.inner_apply]
      rfl
    _ = ∫ point in chart.chart.target, chart.volumeDensity data point *
        source (chart.chart.symm point) * test point :=
      chart.integral_coordinateTestLift data hinterior source test
        ((chart.aestronglyMeasurable_source_coordinate_pullback data hinterior source).mul
          htest.continuous.aestronglyMeasurable)
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet
        (ball_subset_closedBall.trans htarget)
      intro point hpoint
      have hzero : test point = 0 := image_eq_zero_of_notMem_tsupport
        (fun hsupport => hpoint.2 (htestBall hsupport))
      rw [hzero, mul_zero]

end JSPPenrose.SmoothCoordinateChart
