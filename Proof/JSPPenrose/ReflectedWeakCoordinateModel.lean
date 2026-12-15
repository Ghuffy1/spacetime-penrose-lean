module

public import JSPPenrose.WeakCoordinateModels
public import JSPPenrose.LocalReflectedWeakSolution

/-!
A genuine upper-half residual yields a zero-datum full-ball weak coordinate
model after Neumann reflection and the exact bounded metric-source drift.
Only the principal coefficient identity on the working ball is used.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

theorem exists_reflected_metric_homogeneous_solution
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (hradius : 0 < radius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (hprincipal : ∀ point ∈ Metric.ball base radius, ∀ row column,
      operator.a point row column = reflectedMatrix normal matrix point row column)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight function : SpatialPoint → ℝ)
    (hcoefficientMeasurable : Measurable coefficient) (hweightMeasurable : Measurable weight)
    (hsmooth : ContDiffOn ℝ 1 function
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ Metric.closedBall base radius, point normal = 0 →
      fderivWithin ℝ function
        (Metric.closedBall base radius ∩ {other | 0 ≤ other normal}) point
          (EuclideanSpace.single normal 1) = 0)
    (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ‖coefficient point‖ ≤ coefficientBound)
    (hweight : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal → |weight point| ≤ weightBound)
    (hcoercive : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ellipticity * ‖(WithLp.toLp 2 (fun index => partialD index function point) : SpatialPoint)‖ ^ 2 ≤
        ⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
          WithLp.toLp 2 (fun index => partialD index function point)⟫)
    (hvalueL2 : MemLp (evenExtension normal function) 2 (volume.restrict (Metric.ball base radius)))
    (hgradientL2 : ∀ index, MemLp
      (gradientExtension normal (fun coordinate => partialD coordinate function) index) 2
        (volume.restrict (Metric.ball base radius)))
    (hflux : ∀ column, IntegrableOn
      (fun point => ∑ row, matrix point row column * partialD row function point)
        (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hsource : IntegrableOn
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
          WithLp.toLp 2 (fun index => partialD index function point)⟫))
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hresidual : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      (∫ point in upperHalfSpace normal,
        (∑ column, (∑ row, matrix point row column * partialD row function point) *
          partialD column test point) - weight point * Real.sqrt
            (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
              WithLp.toLp 2 (fun index => partialD index function point)⟫) * test point) = 0)
 :
    ∃ (driftOperator : FullEllipticOp 3) (value : H1amb (Metric.ball base radius)),
      driftOperator.a = operator.a ∧ driftOperator.c = (fun _ => 0) ∧
      Nonempty (IsLipCoeff driftOperator.toEllipticCoeff) ∧
      IsLocalWeakSolution driftOperator (Metric.ball base radius) value 0 ∧
      (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (Metric.ball base radius)]
        evenExtension normal function := by
  let gradient : SpatialPoint → SpatialPoint :=
    fun point => WithLp.toLp 2 (fun index => partialD index function point)
  let extendedGradient := reflectedGradientVector normal gradient
  let extendedCoefficient := reflectedMetricOperator normal coefficient
  let extendedWeight := evenExtension normal weight
  have hgradientMeasurable : Measurable gradient := by
    apply (WithLp.measurable_toLp 2 (SpatialIndex → ℝ)).comp
    apply Measurable.of_eval
    intro index
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single index (1 : ℝ))).continuous.measurable).comp
      (measurable_fderiv ℝ function)
  have hextendedGradient := reflectedGradientVector_measurable normal hgradientMeasurable
  have hextendedCoefficient := reflectedMetricOperator_measurable normal hcoefficientMeasurable
  have hextendedWeight := signedExtension_measurable normal 1 hweightMeasurable
  have hgradientEqual (index : SpatialIndex) :
      (fun point => extendedGradient point index) =
        gradientExtension normal (fun coordinate => partialD coordinate function) index := by
    funext point
    exact reflectedGradientVector_apply normal index gradient point
  have hgradientFamily : (fun index point => extendedGradient point index) =
      gradientExtension normal (fun coordinate => partialD coordinate function) := by
    funext index
    exact hgradientEqual index
  have hextendedL2 (index : SpatialIndex) :
      MemLp (fun point => extendedGradient point index) 2 (volume.restrict (Metric.ball base radius)) := by
    rw [hgradientEqual]
    exact hgradientL2 index
  have hweakGradient : HasWeakGradOn (Metric.ball base radius) (evenExtension normal function)
      (fun index point => extendedGradient point index) := by
    rw [hgradientFamily]
    exact hasWeakGradOn_evenExtension_halfBall normal radius base hbase hsmooth
  have hreflected := localWeakSol_reflected_of_local_residual normal radius base hbase matrix
    (fun index => partialD index function) function
    (fun point => weight point * Real.sqrt (⟪coefficient point (gradient point), gradient point⟫))
    operator hprincipal htransport hpotential hgradientL2 hflux hsource hresidual
  have hreflectedSource :
      evenExtension normal (fun point => weight point * Real.sqrt
        (⟪coefficient point (gradient point), gradient point⟫)) =
      (fun point => extendedWeight point * Real.sqrt
        (⟪extendedCoefficient point (extendedGradient point), extendedGradient point⟫)) := by
    funext point
    exact reflected_metric_source normal coefficient weight gradient point
  have hweakEquation : LocalWeakSol (Metric.ball base radius) operator.a operator.b operator.c
      (fun point => extendedWeight point * Real.sqrt
        (⟪extendedCoefficient point (extendedGradient point), extendedGradient point⟫))
      (evenExtension normal function) (fun index point => extendedGradient point index) := by
    rw [hgradientFamily]
    rw [hreflectedSource] at hreflected
    exact hreflected
  have hgeometry : ∀ᵐ point ∂volume.restrict (Metric.ball base radius),
      ellipticity * ‖extendedGradient point‖ ^ 2 ≤
        ⟪extendedCoefficient point (extendedGradient point), extendedGradient point⟫ ∧
      ‖extendedCoefficient point‖ ≤ coefficientBound ∧ |extendedWeight point| ≤ weightBound :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun point hpoint =>
      reflected_metric_bounds normal base hbase radius coefficient weight gradient
        ellipticity coefficientBound weightBound hcoefficient hweight hcoercive point hpoint
  have hhomogeneous := isLocalWeakSolution_withMetricSourceDrift operator htransport hpotential
    extendedCoefficient extendedWeight extendedGradient hextendedCoefficient hextendedWeight
    hextendedGradient ellipticity coefficientBound weightBound hellipticity hcoefficientBound
    hweightBound hgeometry (evenExtension normal function) hvalueL2 hextendedL2 hweakGradient hweakEquation
  let driftOperator := withMetricSourceDrift operator extendedCoefficient extendedWeight extendedGradient
    hextendedCoefficient hextendedWeight hextendedGradient ellipticity coefficientBound weightBound
      hellipticity hcoefficientBound hweightBound
  refine ⟨driftOperator, _, rfl, rfl, ⟨hoperator⟩, hhomogeneous, ?_⟩
  · exact hvalueL2.coeFn_toLp


/-- Construct the actual doubled boundary coordinate model from its upper
weak residual and the local coordinate inverse identities. -/
theorem exists_reflected_metric_local_model
    {X : Type*} [TopologicalSpace X]
    (original : X → ℝ) (center : X)
    (normal : SpatialIndex) (coordinate : X → SpatialPoint)
    (hcoordinateContinuous : ContinuousAt coordinate center)
    (parametrization : SpatialPoint → X)
    (hleftInverse : ∀ᶠ point in 𝓝 center,
      0 ≤ coordinate point normal ∧ parametrization (coordinate point) = point)
    (base : SpatialPoint) (hcoordinateBase : coordinate center = base) (hbase : base normal = 0)
    {radius : ℝ} (hradius : 0 < radius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (matrix : SpatialPoint → SpatialIndex → SpatialIndex → ℝ)
    (hprincipal : ∀ point ∈ Metric.ball base radius, ∀ row column,
      operator.a point row column = reflectedMatrix normal matrix point row column)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ)
    (hcoefficientMeasurable : Measurable coefficient) (hweightMeasurable : Measurable weight)
    (hsmooth : ContDiffOn ℝ 1 (original ∘ parametrization)
      (Metric.closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ Metric.closedBall base radius, point normal = 0 →
      fderivWithin ℝ (original ∘ parametrization)
        (Metric.closedBall base radius ∩ {other | 0 ≤ other normal}) point
          (EuclideanSpace.single normal 1) = 0)
    (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ‖coefficient point‖ ≤ coefficientBound)
    (hweight : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal → |weight point| ≤ weightBound)
    (hcoercive : ∀ point ∈ Metric.ball base radius, 0 ≤ point normal →
      ellipticity * ‖(WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point) : SpatialPoint)‖ ^ 2 ≤
        ⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point)),
          WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point)⟫)
    (hvalueL2 : MemLp (evenExtension normal (original ∘ parametrization)) 2 (volume.restrict (Metric.ball base radius)))
    (hgradientL2 : ∀ index, MemLp
      (gradientExtension normal (fun coordinate => partialD coordinate (original ∘ parametrization)) index) 2
        (volume.restrict (Metric.ball base radius)))
    (hflux : ∀ column, IntegrableOn
      (fun point => ∑ row, matrix point row column * partialD row (original ∘ parametrization) point)
        (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hsource : IntegrableOn
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point)),
          WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point)⟫))
      (Metric.ball base radius ∩ upperHalfSpace normal) volume)
    (hresidual : ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
      tsupport test ⊆ Metric.ball base radius →
      (∫ point in upperHalfSpace normal,
        (∑ column, (∑ row, matrix point row column * partialD row (original ∘ parametrization) point) *
          partialD column test point) - weight point * Real.sqrt
            (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point)),
              WithLp.toLp 2 (fun index => partialD index (original ∘ parametrization) point)⟫) * test point) = 0)
 :
    ∃ model : LocalWeakCoordinateModel original center, model.source = 0 := by
  obtain ⟨driftOperator, value, hmatrix, hzero, ⟨hlip⟩, hsolution, hvalue⟩ :=
    exists_reflected_metric_homogeneous_solution normal base hbase hradius operator hoperator matrix
      hprincipal htransport hpotential coefficient weight (original ∘ parametrization)
      hcoefficientMeasurable hweightMeasurable hsmooth hnormal ellipticity coefficientBound weightBound
      hellipticity hcoefficientBound hweightBound hcoefficient hweight hcoercive hvalueL2 hgradientL2
      hflux hsource hresidual
  have hnormalCoordinate : coordinate center normal = 0 := by
    rw [hcoordinateBase]
    exact hbase
  have hregular' : ContDiffOn ℝ 1 (original ∘ parametrization)
      (Metric.closedBall (coordinate center) radius ∩ {point | 0 ≤ point normal}) := by
    simpa only [hcoordinateBase] using hsmooth
  have hnormal' : ∀ point ∈ Metric.closedBall (coordinate center) radius, point normal = 0 →
      fderivWithin ℝ (original ∘ parametrization)
        (Metric.closedBall (coordinate center) radius ∩ {other | 0 ≤ other normal}) point
          (EuclideanSpace.single normal 1) = 0 := by
    simpa only [hcoordinateBase] using hnormal
  subst base
  refine ⟨localWeakCoordinateModel_of_boundary_chart original center normal coordinate
    hcoordinateContinuous parametrization hnormalCoordinate hleftInverse hradius hregular' hnormal'
    driftOperator hlip hzero value 0 hsolution ?_ hvalue, rfl⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (coordinate center) radius))]
    with point hpoint
  rw [hpoint]
  exact le_rfl

end JSPPenrose.WeakComparison
