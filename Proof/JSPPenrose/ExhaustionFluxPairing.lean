import JSPPenrose.ExhaustionTotalError

/-! Intrinsic flux tested against a scalar function and its coordinate expression. The coordinate field already includes the volume density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


variable {P}

omit [T2Space M] in
theorem gradient_in_chart (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    data.gradient function (chart.chart.symm point) =
      ∑ index, _root_.gradient (function ∘ chart.chart.symm) point index •
        chart.coordinateCovectorGradient data index (chart.chart.symm point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := chart.coordinateBasis hpoint
  have hpairing (index direction : SpatialIndex) :
      data.metric.inner (chart.chart.symm point)
        (chart.coordinateCovectorGradient data index (chart.chart.symm point)) (chart.coordinateBasis hpoint direction) =
          if index = direction then 1 else 0 := by
    rw [SmoothCoordinateChart.coordinateCovectorGradient, data.gradient_pairing]
    have hcoordinate : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
        (fun other => chart.chart other index) (chart.chart.symm point) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp_contMDiffAt
        (chart.chart_smooth.contMDiffAt
          (chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)))).mdifferentiableAt (by simp)
    change mvfderiv (I := 𝓡∂ 3) (fun other => chart.chart other index) (chart.chart.symm point)
      (chart.coordinateBasis hpoint direction) = _
    rw [← chart.coordinateVector_eq_basis direction hpoint,
      chart.coordinateVector_derivative direction hpoint hcoordinate]
    have hequal : (fun other => chart.chart other index) ∘ chart.chart.symm =ᶠ[𝓝 point]
        (EuclideanSpace.proj (𝕜 := ℝ) index : SpatialPoint → ℝ) := by
      filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
      change chart.chart (chart.chart.symm other) index = other index
      rw [chart.chart.right_inv hother]
    change fderiv ℝ ((fun other => chart.chart other index) ∘ chart.chart.symm) point
      (spatialDirection direction) = _
    rw [hequal.fderiv_eq, (EuclideanSpace.proj (𝕜 := ℝ) index).fderiv]
    change (spatialDirection direction) index = _
    simp [spatialDirection]
  have hbasis (direction : SpatialIndex) :
      data.metric.inner (chart.chart.symm point) (data.gradient function (chart.chart.symm point))
          (basis direction) =
        data.metric.inner (chart.chart.symm point)
          (∑ index, _root_.gradient (function ∘ chart.chart.symm) point index •
            chart.coordinateCovectorGradient data index (chart.chart.symm point)) (basis direction) := by
    rw [data.gradient_pairing]
    change mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
      (chart.coordinateBasis hpoint direction) = _
    rw [← chart.coordinateVector_eq_basis direction hpoint,
      chart.coordinateVector_derivative direction hpoint hfunction, chart.coordinateVector_eq_basis direction hpoint]
    simpa only [map_sum, map_smul, sum_apply, smul_apply,
      smul_eq_mul, hpairing, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using (gradient_coordinate_apply (function ∘ chart.chart.symm) point direction).symm
  apply ext_inner_right ℝ
  intro vector
  change data.metric.inner (chart.chart.symm point) _ vector = data.metric.inner (chart.chart.symm point) _ vector
  rw [← basis.sum_repr vector]
  simp only [map_sum, map_smul, smul_eq_mul, hbasis]


def LocalLimit.action (G : P.LocalLimit) (φ : M → ℝ) (p : M) : ℝ :=
  4 * IntrinsicFixedProfileSecondMap.conformalWeight data G.Z G.F P.n P.positive p *
    principalTensor data G.Z G.F P.n P.positive p (data.gradient G.Z p) (data.gradient φ p) +
    data.metric.inner p (IntrinsicFixedProfileSecondMap.vectorLoad data G.Z G.F P.n P.positive 0 p)
      (data.gradient φ p)

theorem LocalLimit.action_chart (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {x : SpatialPoint} (hx : x ∈ c.chart.target) {φ : M → ℝ}
    (hφ : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) φ (c.chart.symm x)) :
    c.volumeDensity data x * G.action φ (c.chart.symm x) =
      ∑ k, P.chartFlux c G.F G.Z k x * partialDerivative k (φ ∘ c.chart.symm) x := by
  have hf := (G.regular.1 (c.chart.symm x)).mdifferentiableAt one_ne_zero
  have hz := (G.regular.2 (c.chart.symm x)).mdifferentiableAt one_ne_zero
  unfold LocalLimit.action chartFlux
  rw [gradient_in_chart c data G.Z hx hz,
    gradient_in_chart c data φ hx hφ]
  simp only [c.canonical_flux_eq_original_weighted_fields data G.Z G.F P.n 0 P.positive hx hf,
    add_mul,Finset.sum_add_distrib,mul_add,map_sum,map_smul,sum_apply,
    smul_apply,smul_eq_mul,Finset.mul_sum,Finset.sum_mul,
    gradient_coordinate_apply]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [weightedPrincipal,partialD,partialDerivative,spatialDirection]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only [weightedDrift,PiLp.toLp_apply,partialD,partialDerivative,spatialDirection]
    ring

end JSPPenrose.FixedProfileJet.ExhaustionData
