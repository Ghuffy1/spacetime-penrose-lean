module

public import JSPPenrose.CoordinateDriftIntegral
public import JSPPenrose.ContinuousConormalWeakEquation

/-! The original vector load retains its density and sign in boundary coordinates. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ConormalBoundaryPatch

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace
open NeumannReflection EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conormalDriftMeasurableSpace : MeasurableSpace M := borel M
local instance conormalDriftBorelSpace : BorelSpace M := ⟨rfl⟩

def weightedDrift (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (field : SpatialVectorField M) : SpatialPoint → SpatialPoint := fun point =>
  WithLp.toLp 2 (fun direction => Real.sqrt (patch.regularityMetric data point).det *
    data.metric.inner (patch.coordinates.parametrization point)
      (field (patch.coordinates.parametrization point))
      (patch.coordinateCovectorGradient data direction (patch.coordinates.parametrization point)))

theorem weightedDrift_pairing (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (field : SpatialVectorField M) (scalar : M → ℝ)
    (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    {point : SpatialPoint} (hpoint : point ∈ openUpperHalfBall 0 patch.base patch.radius) :
    Real.sqrt (patch.regularityMetric data point).det *
      data.metric.inner (patch.coordinates.parametrization point)
        (field (patch.coordinates.parametrization point))
        (data.gradient scalar (patch.coordinates.parametrization point)) =
      inner ℝ (patch.weightedDrift data field point)
        (gradient (scalar ∘ patch.coordinates.parametrization) point) := by
  have htarget := patch.mem_interiorCoordinateChart_target le_rfl
    ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
  have hpair := patch.interiorCoordinateChart.weightedDrift_pairing data field scalar hscalar htarget
  simpa only [SmoothCoordinateChart.weightedDrift, weightedDrift,
    patch.interiorCoordinateChart_density data htarget,
    SmoothCoordinateChart.coordinateCovectorGradient, coordinateCovectorGradient,
    interiorCoordinateChart_coordinate, interiorCoordinateChart_inverse] using hpair

theorem integral_drift_boundaryTest (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    {domain : Set M} (field : SpatialVectorField M)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    {radius : ℝ} (hpatch : radius ≤ patch.radius)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (hball : tsupport test ⊆ ball patch.base radius)
    (hinside : patch.coordinates.parametrization '' (tsupport test ∩ range (𝓡∂ 3)) ⊆ domain) :
    (∫ point in domain, data.metric.inner point (field point)
      (data.gradient (patch.boundaryTestLift test) point) ∂data.volume) =
      ∫ point in openUpperHalfBall 0 patch.base radius,
        inner ℝ (patch.weightedDrift data field point) (gradient test point) := by
  let lifted := patch.boundaryTestLift test
  let pairing := fun point => data.metric.inner point (field point) (data.gradient lifted point)
  have hlargeSupport := hball.trans (ball_subset_ball hpatch)
  have hlifted := patch.boundaryTestLift_contMDiff test htest hsupport hlargeSupport
  have hsupportDomain : tsupport lifted ⊆ domain :=
    (patch.boundaryTestLift_tsupport_subset test hsupport hlargeSupport).trans hinside
  have hsupportPatch : tsupport lifted ⊆ patch.coordinates.domain := by
    intro point hp
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      patch.boundaryTestLift_tsupport_subset test hsupport hlargeSupport hp
    exact patch.parametrization_mem_domain_of_mem_open_ball
      (hlargeSupport hcoordinate.1) hcoordinate.2
  have hzero (point : M) (hp : point ∉ tsupport lifted) : pairing point = 0 := by
    have hgradient : data.gradient lifted point = 0 := by
      rw [data.gradient_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hp)]
      let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
      unfold SmoothInitialData.gradient
      simp only [mvfderiv_zero, map_zero]
    simp only [pairing, hgradient, map_zero]
  have hcontinuous : Continuous pairing := by
    apply continuous_iff_continuousAt.mpr
    intro point
    by_cases hp : point ∈ domain
    · exact (SmoothInitialData.tensorEvaluation_contMDiffAt_zero
        ((data.metric.contMDiff point).of_le (by simp)) (hfield point hp)
        (data.gradient_contMDiffAt_zero ((hlifted point).of_le (by simp)))).continuousAt
    · have houtside : point ∉ tsupport lifted := fun hs => hp (hsupportDomain hs)
      have hlocal : pairing =ᶠ[𝓝 point] 0 := by
        have hclosed : IsClosed (tsupport lifted) := isClosed_closure
        filter_upwards [hclosed.isOpen_compl.mem_nhds houtside] with other hother
        exact hzero other hother
      exact hlocal.continuousAt
  have hmeasurable := patch.aestronglyMeasurable_coordinateVolume_of_continuousOn data endChart
    (hcontinuous.comp_continuousOn (patch.coordinates.parametrization_smooth.continuousOn.mono
      (fun point hp => ⟨ball_subset_closedBall hp.1, hp.2⟩)))
  change (∫ point in domain, pairing point ∂data.volume) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun point hp => hzero point (fun hs => hp (hsupportDomain hs)))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun point hp => hzero point (fun hs => hp (hsupportPatch hs)))]
  rw [patch.integral_parametrization data endChart pairing hmeasurable]
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using SmoothInitialData.coordinateBoundary_volume_zero
  have htransport :
      (∫ point in patch.openCoordinateRegion, Real.sqrt (patch.regularityMetric data point).det *
        pairing (patch.coordinates.parametrization point)) =
      ∫ point in patch.openCoordinateRegion,
        inner ℝ (patch.weightedDrift data field point) (gradient test point) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem patch.openCoordinateRegion_measurable,
      ae_restrict_of_ae hnonzero] with point hp hnormal
    have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
      have hrange := hp.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hrange
    have hpositive : 0 < point (0 : SpatialIndex) :=
      lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
    have hupper : point ∈ openUpperHalfBall 0 patch.base patch.radius := ⟨hp.1, hpositive⟩
    have hgradient : gradient (lifted ∘ patch.coordinates.parametrization) point =
        gradient test point := by
      ext direction
      simpa only [gradient_coordinate_apply, partialD, partialDerivative, spatialDirection, lifted] using
        patch.boundaryTestLift_partialD test hupper direction
    exact (patch.weightedDrift_pairing data field lifted hlifted hupper).trans
      (congrArg (fun vector => inner ℝ (patch.weightedDrift data field point) vector) hgradient)
  rw [htransport]
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    patch.openCoordinateRegion_measurable.nullMeasurableSet
  · intro point hp
    refine ⟨ball_subset_ball hpatch hp.1, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact (show (0 : ℝ) < point 0 from hp.2).le
  · filter_upwards [hnonzero] with point hnormal hp
    have hnonnegative : 0 ≤ point (0 : SpatialIndex) := by
      have hrange := hp.1.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hrange
    have hpositive : 0 < point (0 : SpatialIndex) :=
      lt_of_le_of_ne hnonnegative (Ne.symm hnormal)
    have houtside : point ∉ tsupport test := fun hs => hp.2 ⟨hball hs, hpositive⟩
    have hgradient : gradient test point = 0 := by
      unfold gradient
      rw [fderiv_of_notMem_tsupport ℝ houtside, map_zero]
    rw [hgradient, inner_zero_right]

end

end JSPPenrose.ConormalBoundaryPatch
