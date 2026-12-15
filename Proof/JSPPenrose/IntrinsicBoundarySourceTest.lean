module

public import JSPPenrose.IntrinsicBoundarySourceIdentity
public import JSPPenrose.BoundaryCoordinateTestPairing

/-!
Global L2 sources paired with genuine boundary-coordinate tests.
The change of volume uses the actual sheared metric density. The normal
face has zero bulk volume, so the formula restricts to the strict upper
half-ball while the tests may retain nonzero physical-boundary values.

The measurable inverse construction follows IntrinsicLocalSourceTest.
Compact metric-density bounds also give the local L2 and test-product
integrability required by the boundary weak equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open EllipticPdes.Sobolev
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M}

local instance boundarySourceTestMeasurableSpace : MeasurableSpace M := borel M
local instance boundarySourceTestBorelSpace : BorelSpace M := ⟨rfl⟩

theorem aestronglyMeasurable_source_boundary_pullback
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    (source : Lp ℝ 2 data.volume) :
    AEStronglyMeasurable ((source : M → ℝ) ∘ patch.coordinates.parametrization)
      patch.coordinateVolume := by
  classical
  have htarget : MeasurableSet patch.coordinates.target := by
    change MeasurableSet (closedBall patch.base patch.radius ∩ range (𝓡∂ 3))
    exact isClosed_closedBall.measurableSet.inter (𝓡∂ 3).isClosed_range.measurableSet
  let inverse : SpatialPoint → M := patch.coordinates.target.piecewise
    patch.coordinates.parametrization (fun _ => patch.center.val)
  have hinverse : Measurable inverse :=
    patch.coordinates.parametrization_smooth.continuousOn.measurable_piecewise
      continuousOn_const htarget
  have hcoordinate : AEMeasurable patch.coordinates.coordinate
      (data.volume.restrict patch.coordinates.domain) :=
    patch.coordinates.coordinate_smooth.continuousOn.aemeasurable
      patch.coordinates.domain_open.measurableSet
  have hcomposition : inverse ∘ patch.coordinates.coordinate
      =ᵐ[data.volume.restrict patch.coordinates.domain] id := by
    filter_upwards [ae_restrict_mem patch.coordinates.domain_open.measurableSet] with point hpoint
    change inverse (patch.coordinates.coordinate point) = point
    rw [show inverse (patch.coordinates.coordinate point) =
        patch.coordinates.parametrization (patch.coordinates.coordinate point) from
      piecewise_eq_of_mem _ _ _ (patch.coordinates.coordinate_mapsTo hpoint),
      patch.coordinates.parametrization_coordinate point hpoint]
  have hmap : Measure.map inverse patch.coordinateVolume =
      data.volume.restrict patch.coordinates.domain := by
    rw [coordinateVolume, AEMeasurable.map_map_of_aemeasurable hinverse.aemeasurable hcoordinate,
      Measure.map_congr hcomposition, Measure.map_id]
  have hquasi : QuasiMeasurePreserving inverse patch.coordinateVolume data.volume := by
    refine ⟨hinverse.aemeasurable, ?_⟩
    rw [hmap]
    exact Measure.restrict_le_self.absolutelyContinuous
  have htargetAE : ∀ᵐ point ∂patch.coordinateVolume, point ∈ patch.coordinates.target := by
    rw [patch.coordinateVolume_eq endChart]
    filter_upwards [ae_restrict_mem patch.openCoordinateRegion_measurable] with point hpoint
    exact ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
  apply (Lp.memLp source).aestronglyMeasurable.comp_quasiMeasurePreserving hquasi |>.congr
  filter_upwards [htargetAE] with point hpoint
  change source (inverse point) = source (patch.coordinates.parametrization point)
  rw [show inverse point = patch.coordinates.parametrization point from
    piecewise_eq_of_mem _ _ _ hpoint]

theorem source_inner_boundaryTest
    (patch : BoundaryScalarPatch data) (endChart : AsymptoticEnd M)
    {domain : Set M} (hcompact : IsCompact (closure domain))
    (radius : ℝ) (hradiusPatch : radius ≤ patch.radius)
    (source : Lp ℝ 2 data.volume)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestBall : tsupport test ⊆ ball patch.base radius)
    (hdomain : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain) :
    inner ℝ source (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact
      ((show ManifoldMixedGraph.EnergyGenerator data domain hcompact from
          patch.boundaryTestGenerator test htest hsupport
            (htestBall.trans (ball_subset_ball hradiusPatch)) hdomain) :
              ManifoldMixedGraph.IntrinsicH1 data domain hcompact)) =
      ∫ point in openUpperHalfBall (0 : SpatialIndex) patch.base radius,
        Real.sqrt (patch.regularityMetric point).det *
          source (patch.coordinates.parametrization point) * test point := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let density := fun point => Real.sqrt (patch.regularityMetric point).det
  let generator : ManifoldMixedGraph.EnergyGenerator data domain hcompact :=
    patch.boundaryTestGenerator test htest hsupport
      (htestBall.trans (ball_subset_ball hradiusPatch)) hdomain
  have hsmaller : region ⊆ patch.openCoordinateRegion := by
    intro point hpoint
    refine ⟨ball_subset_ball hradiusPatch hpoint.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  have houtside : ∀ᵐ point : SpatialPoint ∂volume,
      point ∈ patch.openCoordinateRegion \ region →
        density point * source (patch.coordinates.parametrization point) * test point = 0 := by
    filter_upwards [hnonzero] with point hnormal hpoint
    have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
      have hrange := hpoint.1.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hrange
    have hpositive : 0 < point (0 : SpatialIndex) :=
      lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
    have hnotball : point ∉ ball patch.base radius :=
      fun hball => hpoint.2 ⟨hball, hpositive⟩
    have hzero : test point = 0 := image_eq_zero_of_notMem_tsupport
      (fun hsupport => hnotball (htestBall hsupport))
    rw [hzero, mul_zero]
  change inner ℝ source (ManifoldMixedGraph.IntrinsicH1.valueMap data hcompact generator) = _
  rw [ManifoldMixedGraph.IntrinsicH1.valueMap_coe, L2.inner_def]
  calc
    (∫ point, inner ℝ (source point)
        (ManifoldMixedGraph.EnergyGenerator.valueLp data hcompact generator point) ∂data.volume) =
      ∫ point, source point * patch.boundaryTestLift test point ∂data.volume := by
      apply integral_congr_ae
      filter_upwards [ManifoldMixedGraph.EnergyGenerator.valueLp_ae data hcompact generator]
        with point hpoint
      rw [hpoint, Real.inner_apply]
      rfl
    _ = ∫ point in patch.openCoordinateRegion,
        density point * source (patch.coordinates.parametrization point) * test point :=
      patch.integral_boundaryTestLift endChart source test
        ((patch.aestronglyMeasurable_source_boundary_pullback endChart source).mul
          htest.continuous.aestronglyMeasurable)
    _ = _ := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      patch.openCoordinateRegion_measurable.nullMeasurableSet hsmaller houtside

theorem memLp_weighted_source_boundary_pullback
    (patch : BoundaryScalarPatch data) (radius : ℝ) (hradiusPatch : radius ≤ patch.radius)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse patch.coordinates.parametrization
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤ measureBound • data.volume)
    (source : Lp ℝ 2 data.volume) :
    MemLp (fun point => Real.sqrt (patch.regularityMetric point).det *
      source (patch.coordinates.parametrization point)) 2
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) := by
  let region := openUpperHalfBall (0 : SpatialIndex) patch.base radius
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let measure := volume.restrict region
  let density := fun point => Real.sqrt (patch.regularityMetric point).det
  let localSource := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination source
  have hregion : MeasurableSet region := (isOpen_openUpperHalfBall 0 patch.base radius).measurableSet
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hclosed : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hmetric : ContinuousOn patch.regularityMetric compact := fun point hpoint =>
    (((patch.regularityMetric_smooth_and_positive hradiusPatch).1 point hpoint).continuousWithinAt).mono
      inter_subset_right
  have hdensity : ContinuousOn density compact :=
    (show Continuous (fun matrix : CovariantTensor => Real.sqrt matrix.det) from
      continuous_id.matrix_det.sqrt).comp_continuousOn hmetric
  have hdensityTop : MemLp density ⊤ measure :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hclosed hsubset hdensity ⊤
  have hsourceAE : (localSource : SpatialPoint → ℝ)
      =ᵐ[measure] (source : M → ℝ) ∘ patch.coordinates.parametrization := by
    filter_upwards [ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound
      hdomination source, ae_restrict_mem hregion] with point hpullback hpoint
    change localSource point = source (patch.coordinates.parametrization point)
    have hsourceAt : localSource point = source (inverse point) := hpullback
    exact hsourceAt.trans (congrArg (source : M → ℝ) (hinverseEq hpoint))
  have hproduct : MemLp (fun point => density point * localSource point) 2 measure :=
    hdensityTop.mul (Lp.memLp localSource)
  apply hproduct.ae_eq
  filter_upwards [hsourceAE] with point hpoint
  change density point * localSource point = density point * source (patch.coordinates.parametrization point)
  simpa only [Function.comp_apply] using congrArg (fun value : ℝ => density point * value) hpoint

theorem integrable_weighted_source_boundary_test
    (patch : BoundaryScalarPatch data) (radius : ℝ) (hradiusPatch : radius ≤ patch.radius)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse patch.coordinates.parametrization
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius))
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) ≤ measureBound • data.volume)
    (source : Lp ℝ 2 data.volume) (test : SpatialPoint → ℝ) (htest : Continuous test) :
    IntegrableOn (fun point => Real.sqrt (patch.regularityMetric point).det *
      source (patch.coordinates.parametrization point) * test point)
      (openUpperHalfBall (0 : SpatialIndex) patch.base radius) volume := by
  have htestLp : MemLp test 2
      (volume.restrict (openUpperHalfBall (0 : SpatialIndex) patch.base radius)) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact
      (isOpen_openUpperHalfBall 0 patch.base radius).measurableSet
      (isCompact_closedBall patch.base radius) (fun _ hpoint => ball_subset_closedBall hpoint.1)
      htest.continuousOn 2
  exact (patch.memLp_weighted_source_boundary_pullback radius hradiusPatch inverse hinverse
    hinverseEq measureBound hmeasureBound hdomination source).integrable_mul htestLp

end

end JSPPenrose.BoundaryScalarPatch
