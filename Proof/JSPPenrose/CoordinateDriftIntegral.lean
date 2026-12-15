module

public import JSPPenrose.ConormalCoordinatePrincipal
public import JSPPenrose.CoordinateTestPairing
public import JSPPenrose.FiniteTensorContinuity
public import JSPPenrose.ScalarEnergyEstimate

/-! Coordinate transport of the original vector load against a smooth test. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open ManifoldMixedGraph EllipticPdes.Sobolev
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance coordinateDriftMeasurableSpace : MeasurableSpace M := borel M
local instance coordinateDriftBorelSpace : BorelSpace M := ⟨rfl⟩

def weightedDrift (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (field : SpatialVectorField M) : SpatialPoint → SpatialPoint := fun point =>
  WithLp.toLp 2 (fun direction => chart.volumeDensity data point *
    data.metric.inner (chart.chart.symm point) (field (chart.chart.symm point))
      (chart.coordinateCovectorGradient data direction (chart.chart.symm point)))

theorem weightedDrift_pairing (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (field : SpatialVectorField M) (scalar : M → ℝ)
    (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.volumeDensity data point * data.metric.inner (chart.chart.symm point)
      (field (chart.chart.symm point)) (data.gradient scalar (chart.chart.symm point)) =
      inner ℝ (chart.weightedDrift data field point) (gradient (scalar ∘ chart.chart.symm) point) := by
  rw [chart.gradient_eq_coordinateCovector_sum data scalar hscalar hpoint]
  simp only [map_sum, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    weightedDrift, PiLp.inner_apply, PiLp.toLp_apply, Real.inner_apply,
    gradient_coordinate_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro direction _
  simp only [partialD, partialDerivative, spatialDirection]
  ring

theorem coordinateTestLift_gradient_zero (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (test : SpatialPoint → ℝ) {point : M}
    (hpoint : point ∉ tsupport (chart.coordinateTestLift test)) :
    data.gradient (chart.coordinateTestLift test) point = 0 := by
  rw [data.gradient_eq_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hpoint)]
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold SmoothInitialData.gradient
  simp only [mvfderiv_zero, map_zero]

theorem integral_drift_coordinateTest (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (domain : Set M) (hopen : IsOpen domain)
    (hinterior : ∀ point ∈ chart.chart.source, (𝓡∂ 3).IsInteriorPoint point)
    (field : SpatialVectorField M)
    (hfield : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 0
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point)
    (region : Set SpatialPoint) (htarget : region ⊆ chart.chart.target)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test)
    (hsupport : HasCompactSupport test) (htestRegion : tsupport test ⊆ region)
    (hdomain : chart.chart.symm '' tsupport test ⊆ domain) :
    (∫ point in domain, data.metric.inner point (field point)
      (data.gradient (chart.coordinateTestLift test) point) ∂data.volume) =
      ∫ point in region, inner ℝ (chart.weightedDrift data field point) (gradient test point) := by
  let lifted := chart.coordinateTestLift test
  let pairing := fun point => data.metric.inner point (field point) (data.gradient lifted point)
  have htestTarget : tsupport test ⊆ chart.chart.target := htestRegion.trans htarget
  have hlifted := chart.coordinateTestLift_contMDiff test htest hsupport htestTarget
  have hsupportDomain : tsupport lifted ⊆ domain :=
    (chart.coordinateTestLift_tsupport_subset test hsupport htestTarget).trans hdomain
  have hsupportSource : tsupport lifted ⊆ chart.chart.source := by
    intro point hp
    obtain ⟨coordinate, hcoordinate, rfl⟩ :=
      chart.coordinateTestLift_tsupport_subset test hsupport htestTarget hp
    exact chart.chart.map_target (htestTarget hcoordinate)
  have hzero (point : M) (hp : point ∉ tsupport lifted) : pairing point = 0 := by
    dsimp only [pairing]
    rw [chart.coordinateTestLift_gradient_zero data test hp, map_zero]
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
  have hmeasurable := chart.aestronglyMeasurable_coordinateVolume_of_continuousOn data hinterior
    (hcontinuous.comp_continuousOn chart.chart.continuousOn_symm)
  change (∫ point in domain, pairing point ∂data.volume) = _
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun point hp => hzero point (fun hs => hp (hsupportDomain hs)))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun point hp => hzero point (fun hs => hp (hsupportSource hs)))]
  have htransport : (∫ point in chart.chart.source, pairing point ∂data.volume) =
      ∫ point in chart.chart.target, chart.volumeDensity data point * pairing (chart.chart.symm point) := by
    calc
      _ = ∫ point in chart.chart.source, (pairing ∘ chart.chart.symm) (chart.chart point) ∂data.volume := by
        apply setIntegral_congr_fun chart.chart.open_source.measurableSet
        intro point hp
        simp only [Function.comp_apply, chart.chart.left_inv hp]
      _ = _ := chart.integral_volumeDensity data hinterior _ hmeasurable
  rw [htransport]
  calc
    _ = ∫ point in chart.chart.target,
        inner ℝ (chart.weightedDrift data field point) (gradient test point) := by
      apply setIntegral_congr_fun chart.chart.open_target.measurableSet
      intro point hp
      exact (chart.weightedDrift_pairing data field lifted hlifted hp).trans
        (congrArg (fun value => inner ℝ (chart.weightedDrift data field point) value)
          (chart.coordinateTestLift_gradient_pullback test hp))
    _ = _ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero chart.chart.open_target.measurableSet htarget
      intro point hp
      have hzeroGradient : gradient test point = 0 := by
        unfold gradient
        rw [fderiv_of_notMem_tsupport ℝ (fun hs => hp.2 (htestRegion hs)), map_zero]
      rw [hzeroGradient, inner_zero_right]

end

end JSPPenrose.SmoothCoordinateChart
