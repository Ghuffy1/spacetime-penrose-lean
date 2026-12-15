import JSPPenrose.RankOneCoordinateTensor
import JSPPenrose.FrozenWithinPrincipal
import JSPPenrose.WeightedInteriorCoefficients
import JSPPenrose.ReflectedTangentialCoefficient
import JSPPenrose.ArtificialSphereShear

/-! The actual within principal in metric-adapted coordinates at a zero Dirichlet face. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold Matrix Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinateCovectorGradient_pairing (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (index direction : SpatialIndex) :
    data.metric.inner (chart.chart.symm point)
      (chart.coordinateCovectorGradient data index (chart.chart.symm point))
      (chart.coordinateBasis hpoint direction) = if index = direction then 1 else 0 := by
  have hcoordinate : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => chart.chart other index) (chart.chart.symm point) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp_contMDiffAt
      (chart.chart_smooth.contMDiffAt
        (chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)))).mdifferentiableAt (by simp)
  rw [coordinateCovectorGradient, data.gradient_pairing]
  change mvfderiv (I := 𝓡∂ 3) (fun other => chart.chart other index) (chart.chart.symm point)
    (chart.coordinateBasis hpoint direction) = _
  rw [← chart.coordinateVector_eq_basis direction hpoint,
    chart.coordinateVector_derivative direction hpoint hcoordinate]
  have hlocal : (fun other => chart.chart other index) ∘ chart.chart.symm =ᶠ[𝓝 point]
      (fun other : SpatialPoint => other index) := by
    filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
    change chart.chart (chart.chart.symm other) index = other index
    rw [chart.chart.right_inv hother]
  change fderiv ℝ ((fun other => chart.chart other index) ∘ chart.chart.symm) point
    (spatialDirection direction) = _
  rw [hlocal.fderiv_eq]
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) index) point (spatialDirection direction) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) index).fderiv]
  change (EuclideanSpace.single direction (1 : ℝ)) index = _
  simp only [EuclideanSpace.single, PiLp.single, PiLp.toLp_apply, Pi.single_apply, eq_comm]

theorem coordinateVector_withinDerivative (chart : SmoothCoordinateChart M)
    (normal : SpatialIndex) (region : Set M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hhalf : point ∈ closedUpperHalfSpace normal)
    (hregion : chart.chart.symm ⁻¹' region ∈ 𝓝[closedUpperHalfSpace normal] point)
    (hfunction : MDifferentiableWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function region (chart.chart.symm point))
    (direction : SpatialIndex) :
    mvfderivWithin (I := 𝓡∂ 3) function region (chart.chart.symm point)
      (chart.coordinateVector direction (chart.chart.symm point)) =
        withinPartial normal direction (function ∘ chart.chart.symm) point := by
  have hparameter := chart.chart_differentiable.symm.mdifferentiableAt hpoint
  have hunique : UniqueMDiffWithinAt 𝓘(ℝ, SpatialPoint)
      (closedUpperHalfSpace normal) point :=
    ((uniqueDiffOn_closedUpperHalfSpace normal) point hhalf).uniqueMDiffWithinAt
  have hchain := congrArg (fun derivative => derivative (spatialDirection direction))
    (mvfderivWithin_comp_of_preimage_mem_nhdsWithin point hfunction
      hparameter.mdifferentiableWithinAt hregion hunique)
  rw [mvfderivWithin_eq_fderivWithin,
    mfderivWithin_eq_mfderiv hunique hparameter] at hchain
  change withinPartial normal direction (function ∘ chart.chart.symm) point =
    mvfderivWithin (I := 𝓡∂ 3) function region (chart.chart.symm point)
      (chart.inverseDifferential point (spatialDirection direction)) at hchain
  rw [← chart.coordinateVector_in_chart direction hpoint] at hchain
  exact hchain.symm

theorem within_principal_coordinate (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (normal : SpatialIndex)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hhalf : point ∈ closedUpperHalfSpace normal)
    (hregion : chart.chart.symm ⁻¹' region ∈ 𝓝[closedUpperHalfSpace normal] point)
    (hfunction : MDifferentiableWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function region (chart.chart.symm point))
    (row column : SpatialIndex) :
    chart.weightedPrincipal data
        (IntrinsicFixedProfileWithin.principalTensor data region prescribed function scale hscale)
        (IntrinsicFixedProfileWithin.conformalWeight data region prescribed function scale hscale)
        point row column =
      chart.volumeDensity data point *
        (4 * IntrinsicFixedProfileWithin.conformalWeight data region prescribed function scale hscale
          (chart.chart.symm point)) *
        ((chart.metricInCoordinates data point)⁻¹ row column -
          IntrinsicFixedProfileWithin.correction data region prescribed function scale hscale
            (chart.chart.symm point) *
          (∑ direction, (chart.metricInCoordinates data point)⁻¹ row direction *
            withinPartial normal direction (function ∘ chart.chart.symm) point) *
          (∑ direction, (chart.metricInCoordinates data point)⁻¹ column direction *
            withinPartial normal direction (function ∘ chart.chart.symm) point)) := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hdual (index direction : SpatialIndex) :
      inner ℝ (chart.coordinateCovectorGradient data index (chart.chart.symm point))
        (chart.coordinateBasis hpoint direction) = if index = direction then 1 else 0 :=
    chart.coordinateCovectorGradient_pairing data hpoint index direction
  have hevaluation := MetricContraction.rankOne_metricDual_evaluation
    (chart.coordinateBasis hpoint)
    (fun index => chart.coordinateCovectorGradient data index (chart.chart.symm point)) hdual
    (data.metric.inner (chart.chart.symm point)) (fun _ _ => rfl)
    (mvfderivWithin (I := 𝓡∂ 3) function region (chart.chart.symm point))
    (IntrinsicFixedProfileWithin.correction data region prescribed function scale hscale
      (chart.chart.symm point)) row column
  rw [chart.gram_coordinateBasis data hpoint] at hevaluation
  simp_rw [← chart.coordinateVector_eq_basis _ hpoint,
    chart.coordinateVector_withinDerivative normal region function hpoint hhalf hregion hfunction] at hevaluation
  exact congrArg (fun value => chart.volumeDensity data point *
    (4 * IntrinsicFixedProfileWithin.conformalWeight data region prescribed function scale hscale
      (chart.chart.symm point)) * value) hevaluation

theorem within_principal_mixed_zero_of_trace (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (region : Set M) (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hball : point ∈ ball base radius) (hzero : point normal = 0)
    (hregion : chart.chart.symm ⁻¹' region ∈ 𝓝[closedUpperHalfSpace normal] point)
    (hfunction : MDifferentiableWithinAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function region (chart.chart.symm point))
    (htrace : ∀ other ∈ ball base radius, other normal = 0 → function (chart.chart.symm other) = 0)
    (hmixed : ∀ index, index ≠ normal →
      (chart.metricInCoordinates data point)⁻¹ index normal = 0 ∧
      (chart.metricInCoordinates data point)⁻¹ normal index = 0)
    (row column : SpatialIndex) (hparity : ¬(row = normal ↔ column = normal)) :
    chart.weightedPrincipal data
        (IntrinsicFixedProfileWithin.principalTensor data region prescribed function scale hscale)
        (IntrinsicFixedProfileWithin.conformalWeight data region prescribed function scale hscale)
        point row column = 0 := by
  have hhalf : point ∈ closedUpperHalfSpace normal := by
    change 0 ≤ point normal
    rw [hzero]
  have hparameter := chart.chart_differentiable.symm.mdifferentiableAt hpoint
  have hcomposition : DifferentiableWithinAt ℝ (function ∘ chart.chart.symm)
      (closedUpperHalfSpace normal) point :=
    (hfunction.comp_of_preimage_mem_nhdsWithin point
      hparameter.mdifferentiableWithinAt hregion).differentiableWithinAt
  rw [chart.within_principal_coordinate data normal region prescribed function scale hscale
    hpoint hhalf hregion hfunction row column]
  apply MetricContraction.rankOne_mixed_zero _ normal _ _ _ hmixed _ row column hparity
  intro index hindex
  exact withinPartial_tangent_zero_of_trace normal index hindex base radius
    hball hzero hcomposition htrace

end

end JSPPenrose.SmoothCoordinateChart
