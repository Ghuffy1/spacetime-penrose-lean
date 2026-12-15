module

public import JSPPenrose.ViscousJangBounds
public import JSPPenrose.IntrinsicLocalSourceTest

/-!
Global almost-everywhere bounds transfer to an actual interior chart
through its proved volume density. This gives a bounded coordinate
source for the same weak viscous Jang solution.
-/

@[expose] public section

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set EllipticPdes.Sobolev
open scoped ContDiff Manifold Topology ENNReal RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance coordinateSourceBoundMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateSourceBoundBorelSpace : BorelSpace M := ⟨rfl⟩

theorem ae_inverse_on_target
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {property : M → Prop} (hproperty : ∀ᵐ point ∂data.volume, property point) :
    ∀ᵐ point ∂volume.restrict chart.chart.target, property (chart.chart.symm point) := by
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
  have hweighted : ∀ᵐ point ∂chart.coordinateVolume data, property (chart.chart.symm point) := by
    filter_upwards [hquasi.ae hproperty, htarget] with point hpropertyPoint hpoint
    rwa [show inverse point = chart.chart.symm point from piecewise_eq_of_mem _ _ _ hpoint]
      at hpropertyPoint
  rw [chart.coordinateVolume_eq data hinterior,
    restrict_withDensity chart.chart.open_target.measurableSet] at hweighted
  have hdensity : AEMeasurable (fun point => ENNReal.ofReal (chart.volumeDensity data point))
      (volume.restrict chart.chart.target) :=
    ((chart.volumeDensity_continuousOn data).aestronglyMeasurable
      chart.chart.open_target.measurableSet).aemeasurable.ennreal_ofReal
  have hpositive : ∀ᵐ point ∂volume.restrict chart.chart.target,
      ENNReal.ofReal (chart.volumeDensity data point) ≠ 0 :=
    (ae_restrict_mem chart.chart.open_target.measurableSet).mono fun point hpoint =>
      (ENNReal.ofReal_pos.mpr (chart.volumeDensity_pos data hpoint)).ne'
  exact (withDensity_absolutelyContinuous' hdensity hpositive).ae_le hweighted

theorem exists_coordinate_viscous_source_bound
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (center : SpatialPoint) (radius : ℝ) (htarget : closedBall center radius ⊆ chart.chart.target)
    (function : ManifoldMixedGraph.IntrinsicH1 data domain hcompact)
    (parameter valueBound : ℝ) (hvalueBound : 0 ≤ valueBound)
    (hvalue : ∀ᵐ point ∂data.volume,
      |ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function point| ≤ valueBound)
    (forcing : L2D (ball center radius))
    (hforcing : forcing =ᵐ[volume.restrict (ball center radius)] fun point =>
      chart.volumeDensity data point *
        (-ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function (chart.chart.symm point) -
          parameter * ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function
            (chart.chart.symm point))) :
    ∃ bound ≥ (0 : ℝ), ∀ᵐ point ∂volume.restrict (ball center radius), |forcing point| ≤ bound := by
  obtain ⟨tensorBound, htensorBound, htensor⟩ :=
    ManifoldMixedGraph.IntrinsicH1.exists_jangTensorSource_pointwise_bound data hcompact
  obtain ⟨rawDensityBound, hdensityBound⟩ := (isCompact_closedBall center radius).exists_bound_of_continuousOn ((chart.volumeDensity_continuousOn data).mono htarget)
  let densityBound := max rawDensityBound 0
  have hdensity (point : SpatialPoint) (hpoint : point ∈ ball center radius) :
      |chart.volumeDensity data point| ≤ densityBound := by
    apply le_trans _ (le_max_left _ _)
    simpa only [Real.norm_eq_abs] using hdensityBound point (ball_subset_closedBall hpoint)
  have hballTarget : ball center radius ⊆ chart.chart.target := ball_subset_closedBall.trans htarget
  have hlocalValue := ae_restrict_of_ae_restrict_of_subset hballTarget
    (chart.ae_inverse_on_target data hinterior hvalue)
  have hlocalTensor := ae_restrict_of_ae_restrict_of_subset hballTarget
    (chart.ae_inverse_on_target data hinterior (htensor function))
  refine ⟨densityBound * (tensorBound + |parameter| * valueBound), by
    dsimp only [densityBound]
    positivity, ?_⟩
  filter_upwards [hforcing, hlocalValue, hlocalTensor, ae_restrict_mem isOpen_ball.measurableSet]
    with point hforcingPoint hvaluePoint htensorPoint hpoint
  rw [hforcingPoint, abs_mul]
  apply mul_le_mul (hdensity point hpoint) _ (abs_nonneg _) (le_max_right _ _)
  calc
    _ ≤ |ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function (chart.chart.symm point)| +
        |parameter| * |ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function
          (chart.chart.symm point)| := by
      simpa only [abs_neg, abs_mul] using abs_sub
        (-ManifoldMixedGraph.IntrinsicH1.jangTensorSource data hcompact function (chart.chart.symm point))
        (parameter * ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact function
          (chart.chart.symm point))
    _ ≤ _ := add_le_add htensorPoint (mul_le_mul_of_nonneg_left hvaluePoint (abs_nonneg _))

end

end JSPPenrose.SmoothCoordinateChart
