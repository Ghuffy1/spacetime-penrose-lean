module

public import JSPPenrose.C1SemilinearInteriorH3
public import JSPPenrose.WeakH3SourceH2InteriorH4
public import JSPPenrose.ScalarH4C2
public import JSPPenrose.ClassicalEquationOfWeak
public import JSPPenrose.InteriorMetricWeakModel
public import JSPPenrose.CofinalScalarWeakSolution

/-!
For a fixed nonzero regularizer scale, a C1 solution of the semilinear
interior weak equation has genuine H3 fields, an H2 source, and an H4
derivative family on smaller balls. The continuous scalar representative
is therefore C2. The geometric weak equation then agrees pointwise with
the intrinsic Laplacian equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

namespace WeakRegularizedSource

set_option backward.isDefEq.respectTransparency true in
def isCkCoeff_of_smooth_matrix
    (principal : EllipticCoeff 3) (matrix : TensorField) (hequal : principal.a = matrix)
    (hsmooth : ContDiff ℝ ∞ matrix) (bounds : ℕ → ℝ)
    (hboundNonnegative : ∀ order, 0 ≤ bounds order)
    (hbound : ∀ order point, ‖iteratedFDeriv ℝ order matrix point‖ ≤ bounds order)
    (order : ℕ) : IsCkCoeff (d := 3) principal order :=
  set_option backward.isDefEq.respectTransparency false in by
    refine {
      contDiff := ?_
      bound := bounds
      bound_nonneg := hboundNonnegative
      iteratedFDeriv_bdd := ?_
    }
    · intro row column
      rw [hequal]
      exact ((tensorEntryMap row column).contDiff.comp hsmooth).of_le (by simp)
    · intro row column derivativeOrder _hpositive _hle point
      rw [hequal]
      apply ContinuousMultilinearMap.opNorm_le_bound (hboundNonnegative derivativeOrder)
      intro directions
      rw [iteratedFDeriv_tensorEntry hsmooth.contDiffAt derivativeOrder (by simp) directions row column]
      exact (Matrix.norm_apply_le_norm _).trans
        (((iteratedFDeriv ℝ derivativeOrder matrix point).le_opNorm directions).trans
          (mul_le_mul_of_nonneg_right (hbound derivativeOrder point) (by positivity)))

def zeroLowerCoefficients (operator : FullEllipticOp 3)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (order : ℕ) : IsWkInftyLower operator order :=
  IsWkInftyLower.ofBundles
    (fun _ => by rw [htransport]; exact IsWkInfty.const 0 order)
    (by rw [hzeroth]; exact IsWkInfty.const 0 order)

def firstJetCoefficients_of_isCkCoeff
    (operator : FullEllipticOp 3) (coefficients : IsCkCoeff operator.toEllipticCoeff 3)
    (base : SpatialPoint) (radius : ℝ) : InteriorFirstJetCoefficients operator base radius := by
  let weak := coefficients.toIsWkInftyCoeff
  exact {
    firstCoefficient := fun direction row column => weak.D [direction] row column
    secondCoefficient := fun direction row column => weak.D [column, direction] row column
    firstBound := weak.bound 1
    secondBound := weak.bound 2
    firstBound_nonneg := weak.bound_nonneg 1
    secondBound_nonneg := weak.bound_nonneg 2
    firstCoefficient_eq := fun direction row column => Eventually.of_forall fun _ => rfl
    coefficientPair := fun direction row column => {
      measurable := weak.D_meas row column [direction] (by simp)
      measurable_deriv := weak.D_meas row column [column, direction] (by simp)
      hasWeakPartial := weak.D_step row column column [direction] (by simp)
      bdd := ⟨weak.bound 1, weak.ess_bdd row column [direction] (by simp)⟩
      bdd_deriv := ⟨weak.bound 2, weak.ess_bdd row column [column, direction] (by simp)⟩
    }
    firstCoefficient_bound := fun direction row column => weak.ess_bdd row column [direction] (by simp)
    secondCoefficient_bound := fun direction row column => weak.ess_bdd row column [column, direction] (by simp)
  }

theorem contDiffOn_two_of_C1_semilinear_interior_weak_solution
    (operator : FullEllipticOp 3) (hfirstCoefficient : IsC1Coeff operator.toEllipticCoeff)
    (hprincipal : IsWkInftyCoeff operator.toEllipticCoeff 3)
    (hlower : IsWkInftyLower operator 2)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius outerRadius : ℝ}
    (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficients : InteriorFirstJetCoefficients operator base (7 * radius / 8))
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 forcing point)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hcoercive : ∀ point ∈ closedBall base outerRadius, ∀ value : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
      function (fun index => partialD index function)) :
    ContDiffOn ℝ 2 function (ball base (radius / 8)) := by
  have hthreeQuarterRadius : 3 * radius / 4 < 7 * radius / 8 := by linarith
  have hsevenEighth : 7 * radius / 8 < radius := by linarith
  obtain ⟨hessian, third, hhessian, hthird⟩ :=
    exists_C1_semilinear_interior_third_weak_derivatives operator hfirstCoefficient.toIsLipCoeff
      htransport hzeroth base hthreeQuarterRadius hsevenEighth hradii coefficients
      coefficient weight regularizer forcing function
      (fun point hpoint => (hcoefficient point hpoint).of_le (by norm_num))
      (fun point hpoint => (hweight point hpoint).of_le (by norm_num))
      (fun point hpoint => (hregularizer point hpoint).of_le (by norm_num))
      (fun point hpoint => (hforcing point hpoint).of_le (by norm_num))
      hfunction hcoercive hregularizerNonzero scale hscale hsolution
  have hweakSmall : LocalWeakSol (ball base (radius / 2)) operator.a operator.b operator.c
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
      function (fun index => partialD index function) :=
    WeakComparison.localWeakSol_restrict (ball_subset_ball (by linarith)) hsolution
  have hthreeQuarterOuter : closedBall base (3 * radius / 4) ⊆ closedBall base outerRadius :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨functionClass, hclass, derivatives, _bound, _hbound, _hderivativeBound⟩ :=
    exists_interior_H4_of_C1_and_weak_H3 operator hfirstCoefficient hprincipal hlower
      base (show 0 < radius / 2 by positivity) (show radius / 2 < 3 * radius / 4 by linarith)
      (closedBall base (radius / 3)) (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith)) coefficient weight regularizer forcing function
      (fun point hpoint => hcoefficient point (hthreeQuarterOuter hpoint))
      (fun point hpoint => hweight point (hthreeQuarterOuter hpoint))
      (fun point hpoint => hregularizer point (hthreeQuarterOuter hpoint))
      (fun point hpoint => hforcing point (hthreeQuarterOuter hpoint))
      (fun point hpoint => hfunction point (hthreeQuarterOuter hpoint))
      (fun first direction point => hessian direction first point)
      (fun first direction last point => third direction first last point)
      hhessian (fun first direction => hthird direction first)
      (fun first direction => Lp.memLp (hessian direction first))
      (fun first direction last => Lp.memLp (third direction first last))
      (fun point hpoint => hcoercive point (hthreeQuarterOuter hpoint))
      (fun point hpoint => hregularizerNonzero point (hthreeQuarterOuter hpoint)) scale hscale hweakSmall
  have hquarterThird : ball base (radius / 4) ⊆ closedBall base (radius / 3) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  apply contDiffOn_two_of_hasIteratedWeakDerivOn_four functionClass derivatives base
    (show 0 < radius / 8 by positivity) (show radius / 8 < radius / 4 by linarith) hquarterThird function
  · intro point hpoint
    exact (hfunction point (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)) hpoint)).continuousAt.continuousWithinAt
  · exact hclass.filter_mono (ae_mono (Measure.restrict_mono hquarterThird le_rfl))

end WeakRegularizedSource

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothCoordinateChart

theorem scalar_contMDiffAt_of_coordinate_contDiffAt
    (chart : SmoothCoordinateChart M) (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ chart.chart.target)
    (hsmooth : ContDiffAt ℝ 2 (function ∘ chart.chart.symm) point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point) := by
  have hsource := chart.chart.map_target hpoint
  have hchart : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) 2 chart.chart (chart.chart.symm point) :=
    (chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hsource)).of_le (by norm_num)
  have hcoordinate : ContMDiffAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, ℝ) 2
      (function ∘ chart.chart.symm) (chart.chart (chart.chart.symm point)) := by
    rw [chart.chart.right_inv hpoint]
    exact hsmooth.contMDiffAt
  have hcomposition := hcoordinate.comp (chart.chart.symm point) hchart
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [chart.chart.open_source.mem_nhds hsource] with other hother
  simp only [Function.comp_def, chart.chart.left_inv hother]

theorem regularized_equation_of_C2_localWeakSol
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region : Set SpatialPoint) (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    (function coefficient regularizer forcing : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : Continuous coefficient) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hsmooth : ContDiffOn ℝ 2 (function ∘ chart.chart.symm) region)
    (hweak : LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0)
      (chart.scaledCoordinateSource data function coefficient regularizer forcing 1)
      (function ∘ chart.chart.symm) (fun direction => partialD direction (function ∘ chart.chart.symm))) :
    ∀ point ∈ region,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point) ∧
      -data.laplacian function (chart.chart.symm point) =
        data.regularizedLaplacianSource function coefficient regularizer forcing (chart.chart.symm point) := by
  let metric := chart.metricInCoordinates data
  let density := fun point => Real.sqrt (metric point).det
  let source := fun point => data.regularizedLaplacianSource function coefficient regularizer forcing
    (chart.chart.symm point)
  have hmetric : ContDiffOn ℝ ∞ metric region :=
    fun point hpoint => (chart.metricInCoordinates_contDiffAt data (htarget hpoint)).contDiffWithinAt
  have hdensity : ContinuousOn density region := by
    intro point hpoint
    have hdet := contDiffAt_tensor_det (fun row column =>
      (tensorEntryMap row column).contDiff.contDiffAt.comp point
        (chart.metricInCoordinates_contDiffAt data (htarget hpoint)))
    exact hdet.continuousAt.sqrt.continuousWithinAt
  have hsourceContinuous : ContinuousOn source region := by
    have hweighted := chart.scaledCoordinateSource_continuousOn_of_C1 data function coefficient
      regularizer forcing 1 hcoefficient hregularizer hforcing region hregion htarget hfunction
    have hweightedEq : chart.scaledCoordinateSource data function coefficient regularizer forcing 1 =
        fun point => density point * source point := by
      funext point
      simp only [scaledCoordinateSource, density, source, metric, one_mul]
    rw [hweightedEq] at hweighted
    have hquotient : ContinuousOn (fun point => (density point * source point) / density point) region :=
      hweighted.div hdensity (fun point hpoint =>
        (Real.sqrt_pos.mpr (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos).ne')
    apply hquotient.congr
    intro point hpoint
    symm
    exact mul_div_cancel_left₀ _
      (Real.sqrt_pos.mpr (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos).ne'
  have hweak' : LocalWeakSol region (weightedInverseMetric metric) (fun _ _ => 0) (fun _ => 0)
      (fun point => density point * source point) (function ∘ chart.chart.symm)
      (fun direction => partialD direction (function ∘ chart.chart.symm)) := by
    have hsourceEquality : chart.scaledCoordinateSource data function coefficient regularizer forcing 1 =
        (fun point => density point * source point) := by
      funext point
      simp only [scaledCoordinateSource, density, source, metric, one_mul]
    rw [hsourceEquality] at hweak
    exact hweak
  have hclassical := coordinate_equation_of_localWeakSol hregion metric
    (function ∘ chart.chart.symm) source hmetric (chart.metricInCoordinates_symmetric data)
    (fun point hpoint => (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos)
    hsmooth hsourceContinuous hweak'
  intro point hpoint
  have hregular := chart.scalar_contMDiffAt_of_coordinate_contDiffAt function (htarget hpoint)
    (hsmooth.contDiffAt (hregion.mem_nhds hpoint))
  refine ⟨hregular, ?_⟩
  rw [chart.laplacian_eq_coordinates_of_contMDiffAt_two data function (htarget hpoint) hregular]
  exact hclassical point hpoint

theorem C2_and_pointwise_equation_of_C1_weak_solution
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (base : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (htarget : closedBall base radius ⊆ chart.chart.target)
    (function coefficient regularizer forcing : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hweak : LocalWeakSol (ball base radius) (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0)
      (chart.scaledCoordinateSource data function coefficient regularizer forcing 1)
      (function ∘ chart.chart.symm) (fun direction => partialD direction (function ∘ chart.chart.symm))) :
    ContDiffOn ℝ 2 (function ∘ chart.chart.symm) (ball base (radius / 16)) ∧
      ∀ point ∈ ball base (radius / 16),
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point) ∧
        -data.laplacian function (chart.chart.symm point) =
          data.regularizedLaplacianSource function coefficient regularizer forcing (chart.chart.symm point) := by
  let metric := chart.metricInCoordinates data
  let inverse := fun point => (metric point)⁻¹
  let density := fun point => Real.sqrt (metric point).det
  let weight := fun point => density point * coefficient (chart.chart.symm point)
  let reg := regularizer ∘ chart.chart.symm
  let force := fun point => density point * forcing (chart.chart.symm point)
  let scalar := function ∘ chart.chart.symm
  have hmetric (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ ∞ metric point := chart.metricInCoordinates_contDiffAt data (htarget hpoint)
  have hpositive (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      (metric point).PosDef := chart.metricInCoordinates_posDef data (htarget hpoint)
  have hinverse (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 inverse point :=
    (contDiffAt_tensor_inverse (hmetric point hpoint) (hpositive point hpoint).det_pos.ne').of_le (by simp)
  have hdensity (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 density point := by
    have hdet := contDiffAt_tensor_det (fun row column =>
      (tensorEntryMap row column).contDiff.contDiffAt.comp point (hmetric point hpoint))
    exact (hdet.sqrt (hpositive point hpoint).det_pos.ne').of_le (by simp)
  have hweight (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 weight point :=
    (hdensity point hpoint).mul ((chart.scalar_contDiffAt coefficient hcoefficient (htarget hpoint)).of_le (by simp))
  have hreg (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 reg point :=
    (chart.scalar_contDiffAt regularizer hregularizer (htarget hpoint)).of_le (by simp)
  have hforce (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ 2 force point :=
    (hdensity point hpoint).mul ((chart.scalar_contDiffAt forcing hforcing (htarget hpoint)).of_le (by simp))
  have hscalar (point : SpatialPoint) (hpoint : point ∈ closedBall base radius) :
      ContDiffAt ℝ 1 scalar point := by
    exact ((hfunction.contMDiffAt (x := chart.chart.symm point)).comp point
      ((chart.inverse_smooth.contMDiffAt (chart.chart.open_target.mem_nhds (htarget hpoint))).of_le
        (by simp))).contDiffAt
  have hcoercive (point : SpatialPoint) (hpoint : point ∈ closedBall base radius)
      (value : SpatialPoint) : 0 ≤ ⟪Elliptic.matrixCLM (inverse point) value, value⟫ := by
    by_cases hzero : value = 0
    · simp [hzero]
    · exact (coordinatePrincipal_positive (hpositive point hpoint) value hzero).le
  obtain ⟨matrix, neighborhood, ellipticity, bounds, hmatrix, _hsupport, _hopen,
      hneighborhood, _hclosureCompact, _hclosureTarget, hmatrixEqual, _hellipticity,
      helliptic, hboundsNonnegative, hbounds⟩ :=
    chart.exists_smooth_elliptic_density_extension data (closedBall base radius)
      (isCompact_closedBall _ _) ⟨base, mem_closedBall_self hradius.le⟩ htarget
  let operator := Elliptic.fullOpOfMatrixExtension matrix hmatrix ellipticity helliptic
    bounds hboundsNonnegative hbounds
  let hC3 : IsCkCoeff operator.toEllipticCoeff 3 :=
    WeakRegularizedSource.isCkCoeff_of_smooth_matrix operator.toEllipticCoeff matrix rfl hmatrix
      bounds hboundsNonnegative hbounds 3
  let hC1 := hC3.toIsC1Coeff (by norm_num)
  let coefficients := WeakRegularizedSource.firstJetCoefficients_of_isCkCoeff operator hC3
    base (7 * (radius / 2) / 8)
  have hprincipal : EqOn (weightedInverseMetric metric) operator.a (ball base radius) := by
    intro point hpoint
    exact (hmatrixEqual (hneighborhood (ball_subset_closedBall hpoint))).symm
  have hsource : EqOn (chart.scaledCoordinateSource data function coefficient regularizer forcing 1)
      (RegularizedNorm.weightedCoordinateSource inverse weight reg force scalar 1) (ball base radius) := by
    intro point hpoint
    exact chart.scaledCoordinateSource_eq_weightedCoordinateSource data function coefficient regularizer forcing 1
      (htarget (ball_subset_closedBall hpoint)) (hfunction.mdifferentiableAt one_ne_zero)
  have hweakOperator : LocalWeakSol (ball base radius) operator.a operator.b operator.c
      (RegularizedNorm.weightedCoordinateSource inverse weight reg force scalar 1)
      scalar (fun direction => partialD direction scalar) :=
    localWeakSol_congr_principal_source isOpen_ball.measurableSet (weightedInverseMetric metric)
      operator.a _ _ scalar (fun direction => partialD direction scalar) hprincipal hsource hweak
  have hC2 : ContDiffOn ℝ 2 scalar (ball base (radius / 16)) := by
    have h := WeakRegularizedSource.contDiffOn_two_of_C1_semilinear_interior_weak_solution
      operator hC1 hC3.toIsWkInftyCoeff
      (WeakRegularizedSource.zeroLowerCoefficients operator rfl rfl 2) rfl rfl base
      (show 0 < radius / 2 by positivity) (show radius / 2 < radius by linarith)
      coefficients inverse weight reg force scalar hinverse hweight hreg hforce hscalar hcoercive
      (fun point _ => (hregularizerPositive (chart.chart.symm point)).ne') 1 one_ne_zero hweakOperator
    have hradiusIdentity : radius / 2 / 8 = radius / 16 := by ring
    simpa only [hradiusIdentity] using h
  refine ⟨hC2, ?_⟩
  have hsmall : ball base (radius / 16) ⊆ ball base radius := ball_subset_ball (by linarith)
  apply chart.regularized_equation_of_C2_localWeakSol data (ball base (radius / 16)) isOpen_ball
    (hsmall.trans (ball_subset_closedBall.trans htarget)) function coefficient regularizer forcing
    hfunction hcoefficient.continuous hregularizer.continuous hforcing.continuous hC2
  have hsmallOperator : LocalWeakSol (ball base (radius / 16)) operator.a
      (fun _ _ => 0) (fun _ => 0)
      (RegularizedNorm.weightedCoordinateSource inverse weight reg force scalar 1)
      scalar (fun direction => partialD direction scalar) := by
    exact WeakComparison.localWeakSol_restrict (operator := operator) hsmall hweakOperator
  exact localWeakSol_congr_principal_source isOpen_ball.measurableSet operator.a
    (weightedInverseMetric metric)
    (RegularizedNorm.weightedCoordinateSource inverse weight reg force scalar 1)
    (chart.scaledCoordinateSource data function coefficient regularizer forcing 1)
    scalar (fun direction => partialD direction scalar)
    (fun point hpoint => (hprincipal (hsmall hpoint)).symm)
    (fun point hpoint => (hsource (hsmall hpoint)).symm) hsmallOperator

end SmoothCoordinateChart

theorem LocalScalarWeakEquations.interior_classical_equation
    (data : SmoothInitialData M) (function coefficient regularizer forcing : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hweak : LocalScalarWeakEquations data function coefficient regularizer forcing) :
    ∀ point, (𝓡∂ 3).IsInteriorPoint point →
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point ∧
      -data.laplacian function point =
        data.regularizedLaplacianSource function coefficient regularizer forcing point := by
  intro point hinterior
  obtain ⟨chart, hpoint, radius, hradius, htarget, hsolution⟩ :=
    hweak.interior_equation point hinterior
  have hsolutionOne : LocalWeakSol (ball (chart.chart point) radius)
      (weightedInverseMetric (chart.metricInCoordinates data)) (fun _ _ => 0) (fun _ => 0)
      (chart.scaledCoordinateSource data function coefficient regularizer forcing 1)
      (function ∘ chart.chart.symm) (fun direction => partialD direction (function ∘ chart.chart.symm)) := by
    have hsourceEquality : chart.scaledCoordinateSource data function coefficient regularizer forcing 1 =
        (fun coordinate => Real.sqrt (chart.metricInCoordinates data coordinate).det *
          data.regularizedLaplacianSource function coefficient regularizer forcing (chart.chart.symm coordinate)) := by
      funext coordinate
      simp only [SmoothCoordinateChart.scaledCoordinateSource, one_mul]
    rw [hsourceEquality]
    exact hsolution
  have hresult := (chart.C2_and_pointwise_equation_of_C1_weak_solution data (chart.chart point)
    hradius htarget function coefficient regularizer forcing hfunction hcoefficient hregularizer
    hforcing hregularizerPositive hsolutionOne).2 (chart.chart point)
      (mem_ball_self (show 0 < radius / 16 by positivity))
  simpa only [chart.chart.left_inv hpoint] using hresult

end

end JSPPenrose
