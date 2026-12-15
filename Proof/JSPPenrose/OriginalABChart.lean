module

public import JSPPenrose.OriginalABDensity
public import JSPPenrose.CoordinateDriftIntegral
public import JSPPenrose.WeightedInteriorCoefficients

/-! The first-jet formulas equal the original second-equation fields in a smooth chart. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle FiberBundle Filter Manifold Matrix Metric Set
open IntrinsicFixedProfileSecondMap
open EllipticPdes.Sobolev
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinateVector_isLocalFrame (chart : SmoothCoordinateChart M) :
    IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ chart.coordinateVector chart.chart.source where
  linearIndependent := by
    intro point hpoint
    have htarget := chart.chart.map_source hpoint
    have hequal : (fun index => chart.coordinateVector index (chart.chart.symm (chart.chart point))) =
        (fun index => chart.coordinateBasis htarget index) :=
      funext fun index => chart.coordinateVector_eq_basis index htarget
    have hlinear : LinearIndependent ℝ (fun index =>
        chart.coordinateVector index (chart.chart.symm (chart.chart point))) := by
      rw [hequal]
      exact (chart.coordinateBasis htarget).linearIndependent
    exact (congrArg (fun q : M => LinearIndependent ℝ
      (fun i => chart.coordinateVector i q)) (chart.chart.left_inv hpoint)).mp hlinear
  generating := by
    intro point hpoint
    have htarget := chart.chart.map_source hpoint
    have hequal : (fun index => chart.coordinateVector index (chart.chart.symm (chart.chart point))) =
        (fun index => chart.coordinateBasis htarget index) :=
      funext fun index => chart.coordinateVector_eq_basis index htarget
    have hgenerating : ⊤ ≤ Submodule.span ℝ (Set.range (fun index =>
        chart.coordinateVector index (chart.chart.symm (chart.chart point)))) := by
      rw [hequal]
      exact (chart.coordinateBasis htarget).span_eq.ge
    exact (congrArg (fun q : M => ⊤ ≤ Submodule.span ℝ
      (Set.range fun i => chart.coordinateVector i q)) (chart.chart.left_inv hpoint)).mp hgenerating
  contMDiffOn := by
    intro index point hpoint
    exact (chart.coordinateVector_smoothAt index hpoint).contMDiffWithinAt

theorem coordinate_frameGram (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    data.frameGram chart.coordinateVector (chart.chart.symm point) = chart.metricInCoordinates data point := by
  ext row column
  exact congrArg₂ (fun v w => data.metric.inner (chart.chart.symm point) v w)
    (chart.coordinateVector_in_chart row hpoint) (chart.coordinateVector_in_chart column hpoint)

theorem coordinate_tensorFrame (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    tensorFrame chart.coordinateVector data.secondFundamentalForm (chart.chart.symm point) =
      chart.tensorInCoordinates data point := by
  ext row column
  exact congrArg₂ (fun v w => data.secondFundamentalForm (chart.chart.symm point) v w)
    (chart.coordinateVector_in_chart row hpoint) (chart.coordinateVector_in_chart column hpoint)

private theorem coordinate_function_frame_derivative (chart : SmoothCoordinateChart M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (row column : SpatialIndex) :
    mvfderiv (I := 𝓡∂ 3) (fun other => chart.chart other row) (chart.chart.symm point)
      (chart.coordinateVector column (chart.chart.symm point)) = if row = column then 1 else 0 := by
  have hcoordinate : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => chart.chart other row) (chart.chart.symm point) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.comp_contMDiffAt
      (chart.chart_smooth.contMDiffAt
        (chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)))).mdifferentiableAt (by simp)
  rw [chart.coordinateVector_derivative column hpoint hcoordinate]
  have hequal : (fun other => chart.chart other row) ∘ chart.chart.symm =ᶠ[𝓝 point]
      (fun other : SpatialPoint => other row) := by
    filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
    change chart.chart (chart.chart.symm other) row = other row
    rw [chart.chart.right_inv hother]
  change fderiv ℝ ((fun other => chart.chart other row) ∘ chart.chart.symm) point
    (spatialDirection column) = _
  rw [hequal.fderiv_eq]
  change fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) row) : SpatialPoint → ℝ) point
    (spatialDirection column) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) row).fderiv]
  change (Pi.single (M := fun _ : SpatialIndex => ℝ) column 1) row = _
  simp [Pi.single_apply, eq_comm]

theorem coordinateCovectorGradient_eq_inverse_sum (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (row : SpatialIndex) :
    chart.coordinateCovectorGradient data row (chart.chart.symm point) =
      ∑ index : SpatialIndex, (chart.metricInCoordinates data point)⁻¹ index row •
        chart.coordinateVector index (chart.chart.symm point) := by
  have hframe := chart.coordinateVector_isLocalFrame
  have hsource := chart.chart.map_target hpoint
  have hderivatives :
      (fun index => mvfderiv (I := 𝓡∂ 3) (fun other => chart.chart other row)
        (chart.chart.symm point) (chart.coordinateVector index (chart.chart.symm point))) =
      Pi.single row (1 : ℝ) := by
    funext index
    simpa only [Pi.single_apply, eq_comm] using
      chart.coordinate_function_frame_derivative hpoint row index
  have hcoeff := frame_gradient_coefficients data hframe hsource (fun other => chart.chart other row)
  rw [hderivatives, chart.coordinate_frameGram data hpoint, Matrix.mulVec_single_one] at hcoeff
  have hexpansion := frame_vector_expansion data hframe hsource
    (chart.coordinateCovectorGradient data row)
  rw [show vectorFrame data chart.coordinateVector (chart.coordinateCovectorGradient data row)
      (chart.chart.symm point) = Matrix.col (chart.metricInCoordinates data point)⁻¹ row from hcoeff]
    at hexpansion
  exact hexpansion

theorem coordinate_vectorFrame_pairing (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (field : SpatialVectorField M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (row : SpatialIndex) :
    vectorFrame data chart.coordinateVector field (chart.chart.symm point) row =
      data.metric.inner (chart.chart.symm point) (field (chart.chart.symm point))
        (chart.coordinateCovectorGradient data row (chart.chart.symm point)) := by
  have hframe := chart.coordinateVector_isLocalFrame
  have hsource := chart.chart.map_target hpoint
  have hcoeff := congrFun (data.frameCoefficients_eq_inverse_gram hframe hsource field) row
  have hcoefficient : vectorFrame data chart.coordinateVector field (chart.chart.symm point) row =
      ∑ index : SpatialIndex, (chart.metricInCoordinates data point)⁻¹ row index *
        data.metric.inner (chart.chart.symm point) (field (chart.chart.symm point))
          (chart.coordinateVector index (chart.chart.symm point)) := by
    simpa only [vectorFrame, data.frameCoefficient_apply_eq hframe hsource,
      chart.coordinate_frameGram data hpoint, Matrix.mulVec, dotProduct] using hcoeff
  rw [hcoefficient, chart.coordinateCovectorGradient_eq_inverse_sum data hpoint row]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro index _
  have hsymmetry : (chart.metricInCoordinates data point)⁻¹ index row =
      (chart.metricInCoordinates data point)⁻¹ row index := by
    simpa only [star_trivial] using (chart.metricInCoordinates_posDef data hpoint).inv.isHermitian.apply row index
  rw [hsymmetry]

theorem coordinate_frame_first_covector (chart : SmoothCoordinateChart M)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    (fun index => mvfderiv (I := 𝓡∂ 3) function (chart.chart.symm point)
      (chart.coordinateVector index (chart.chart.symm point))) =
      WithLp.ofLp (gradient (function ∘ chart.chart.symm) point) := by
  funext index
  rw [chart.coordinateVector_derivative index hpoint hfunction]
  exact (gradient_coordinate_apply _ _ index).symm

theorem densityPrincipal_coordinate_first_jet (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    FixedProfileJet.densityPrincipal (chart.volumeDensity data point) (chart.metricInCoordinates data point)
        (chart.metricInCoordinates data point)⁻¹ scale hscale
        (prescribed (chart.chart.symm point), 0, WithLp.ofLp (gradient (function ∘ chart.chart.symm) point), 0) =
      chart.weightedPrincipal data (principalTensor data prescribed function scale hscale)
        (conformalWeight data prescribed function scale hscale) point := by
  have hframe := chart.coordinateVector_isLocalFrame
  have hsource := chart.chart.map_target hpoint
  have hjet : FixedProfileJet.densityPrincipal (chart.volumeDensity data point)
      (chart.metricInCoordinates data point) (chart.metricInCoordinates data point)⁻¹ scale hscale
      (frameJet data chart.coordinateVector prescribed function (chart.chart.symm point)) =
      FixedProfileJet.densityPrincipal (chart.volumeDensity data point)
        (chart.metricInCoordinates data point) (chart.metricInCoordinates data point)⁻¹ scale hscale
        (prescribed (chart.chart.symm point), 0, WithLp.ofLp (gradient (function ∘ chart.chart.symm) point), 0) := by
    unfold frameJet
    rw [chart.coordinate_frame_first_covector function hpoint hfunction]
    exact FixedProfileJet.densityPrincipal_first_jet _ _ _ _ _ _ _ _ _ _ _
  ext row column
  have hactual := densityPrincipal_frame data hframe hsource prescribed function
    (chart.volumeDensity data point) scale hscale row column
  rw [chart.coordinate_frameGram data hpoint, hjet] at hactual
  rw [← chart.coordinateCovectorGradient_eq_inverse_sum data hpoint row,
    ← chart.coordinateCovectorGradient_eq_inverse_sum data hpoint column] at hactual
  exact hactual

theorem densityDrift_coordinate_first_jet (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale) (homotopy : ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    WithLp.toLp 2 (FixedProfileJet.densityDrift (chart.volumeDensity data point)
        (chart.metricInCoordinates data point)⁻¹ (chart.tensorInCoordinates data point) scale hscale homotopy
        (prescribed (chart.chart.symm point), 0, WithLp.ofLp (gradient (function ∘ chart.chart.symm) point), 0)) =
      chart.weightedDrift data (vectorLoad data prescribed function scale hscale homotopy) point := by
  have hframe := chart.coordinateVector_isLocalFrame
  have hsource := chart.chart.map_target hpoint
  have hjet : FixedProfileJet.densityDrift (chart.volumeDensity data point)
      (chart.metricInCoordinates data point)⁻¹ (chart.tensorInCoordinates data point) scale hscale homotopy
      (frameJet data chart.coordinateVector prescribed function (chart.chart.symm point)) =
      FixedProfileJet.densityDrift (chart.volumeDensity data point)
        (chart.metricInCoordinates data point)⁻¹ (chart.tensorInCoordinates data point) scale hscale homotopy
        (prescribed (chart.chart.symm point), 0, WithLp.ofLp (gradient (function ∘ chart.chart.symm) point), 0) := by
    unfold frameJet
    rw [chart.coordinate_frame_first_covector function hpoint hfunction]
    exact FixedProfileJet.densityDrift_first_jet _ _ _ _ _ _ _ _ _ _ _ _
  have hactual := densityDrift_frame data hframe hsource prescribed function
    (chart.volumeDensity data point) scale hscale homotopy
  rw [chart.coordinate_frameGram data hpoint, chart.coordinate_tensorFrame data hpoint, hjet] at hactual
  ext row
  have hrow := congrFun hactual row
  simpa only [weightedDrift, PiLp.toLp_apply, Pi.smul_apply, smul_eq_mul,
    chart.coordinate_vectorFrame_pairing data _ hpoint row] using hrow

end

end JSPPenrose.SmoothCoordinateChart
