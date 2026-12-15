module

public import JSPPenrose.WeakCoordinateModels

/-!
Interior coordinate models of the actual homogeneous metric-gradient
source equation. The bounded drift is derived from the source.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem exists_metric_homogeneous_solution
    (base : SpatialPoint)
    {radius : ℝ}
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight function : SpatialPoint → ℝ)
    (hcoefficientMeasurable : Measurable coefficient) (hweightMeasurable : Measurable weight)
    (hsmooth : ContDiffOn ℝ 1 function (Metric.ball base radius))
    (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoefficient : ∀ point ∈ Metric.ball base radius, ‖coefficient point‖ ≤ coefficientBound)
    (hweight : ∀ point ∈ Metric.ball base radius, |weight point| ≤ weightBound)
    (hcoercive : ∀ point ∈ Metric.ball base radius, ellipticity * ‖(WithLp.toLp 2 (fun index => partialD index function point) : SpatialPoint)‖ ^ 2 ≤
        ⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
          WithLp.toLp 2 (fun index => partialD index function point)⟫)
    (hvalueL2 : MemLp function 2 (volume.restrict (Metric.ball base radius)))
    (hgradientL2 : ∀ index, MemLp (partialD index function) 2
      (volume.restrict (Metric.ball base radius)))
    (hsolution : LocalWeakSol (Metric.ball base radius) operator.a operator.b operator.c
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index function point)),
          WithLp.toLp 2 (fun index => partialD index function point)⟫))
      function (fun index => partialD index function)) :
    ∃ (driftOperator : FullEllipticOp 3) (value : H1amb (Metric.ball base radius)),
      driftOperator.a = operator.a ∧ driftOperator.c = (fun _ => 0) ∧
      Nonempty (IsLipCoeff driftOperator.toEllipticCoeff) ∧
      IsLocalWeakSolution driftOperator (Metric.ball base radius) value 0 ∧
      (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict (Metric.ball base radius)] function := by
  let gradient : SpatialPoint → SpatialPoint :=
    fun point => WithLp.toLp 2 (fun index => partialD index function point)
  have hgradientMeasurable : Measurable gradient := by
    apply (WithLp.measurable_toLp 2 (SpatialIndex → ℝ)).comp
    apply measurable_pi_lambda
    intro index
    exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single index (1 : ℝ))).continuous.measurable).comp
      (measurable_fderiv ℝ function)
  have hweakGradient : HasWeakGradOn (Metric.ball base radius) function
      (fun index point => gradient point index) :=
    fun test htest hsupport hsubset index =>
      setIntegral_mul_partialD_eq_neg Metric.isOpen_ball hsmooth htest hsupport hsubset index
  have hgeometry : ∀ᵐ point ∂volume.restrict (Metric.ball base radius),
      ellipticity * ‖gradient point‖ ^ 2 ≤ ⟪coefficient point (gradient point), gradient point⟫ ∧
        ‖coefficient point‖ ≤ coefficientBound ∧ |weight point| ≤ weightBound := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with point hpoint
    exact ⟨hcoercive point hpoint, hcoefficient point hpoint, hweight point hpoint⟩
  let driftOperator := withMetricSourceDrift operator coefficient weight gradient
    hcoefficientMeasurable hweightMeasurable hgradientMeasurable ellipticity coefficientBound weightBound
      hellipticity hcoefficientBound hweightBound
  have hhomogeneous := isLocalWeakSolution_withMetricSourceDrift operator htransport hpotential
    coefficient weight gradient hcoefficientMeasurable hweightMeasurable hgradientMeasurable
    ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound
    hgeometry function hvalueL2 hgradientL2 hweakGradient hsolution
  refine ⟨driftOperator, _, rfl, rfl, ⟨hoperator⟩, hhomogeneous, ?_⟩
  exact hvalueL2.coeFn_toLp


theorem exists_metric_local_model
    {X : Type*} [TopologicalSpace X]
    (original : X → ℝ) (center : X)
    (chart : OpenPartialHomeomorph X SpatialPoint) (hcenter : center ∈ chart.source)
    {radius : ℝ} (hradius : 0 < radius)
    (htarget : Metric.ball (chart center) radius ⊆ chart.target)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hpotential : operator.c = fun _ => 0)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (weight : SpatialPoint → ℝ)
    (hcoefficientMeasurable : Measurable coefficient) (hweightMeasurable : Measurable weight)
    (hsmooth : ContDiffOn ℝ 1 (original ∘ chart.symm) (Metric.ball (chart center) radius))
    (ellipticity coefficientBound weightBound : ℝ)
    (hellipticity : 0 < ellipticity) (hcoefficientBound : 0 ≤ coefficientBound)
    (hweightBound : 0 ≤ weightBound)
    (hcoefficient : ∀ point ∈ Metric.ball (chart center) radius, ‖coefficient point‖ ≤ coefficientBound)
    (hweight : ∀ point ∈ Metric.ball (chart center) radius, |weight point| ≤ weightBound)
    (hcoercive : ∀ point ∈ Metric.ball (chart center) radius, ellipticity * ‖(WithLp.toLp 2 (fun index => partialD index (original ∘ chart.symm) point) : SpatialPoint)‖ ^ 2 ≤
        ⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (original ∘ chart.symm) point)),
          WithLp.toLp 2 (fun index => partialD index (original ∘ chart.symm) point)⟫)
    (hvalueL2 : MemLp (original ∘ chart.symm) 2 (volume.restrict (Metric.ball (chart center) radius)))
    (hgradientL2 : ∀ index, MemLp (partialD index (original ∘ chart.symm)) 2
      (volume.restrict (Metric.ball (chart center) radius)))
    (hsolution : LocalWeakSol (Metric.ball (chart center) radius) operator.a operator.b operator.c
      (fun point => weight point * Real.sqrt
        (⟪coefficient point (WithLp.toLp 2 (fun index => partialD index (original ∘ chart.symm) point)),
          WithLp.toLp 2 (fun index => partialD index (original ∘ chart.symm) point)⟫))
      (original ∘ chart.symm) (fun index => partialD index (original ∘ chart.symm))) :
    ∃ model : LocalWeakCoordinateModel original center, model.source = 0 := by
  obtain ⟨driftOperator, value, hprincipal, hpotential, ⟨hlip⟩, hweak, hvalue⟩ :=
    exists_metric_homogeneous_solution (chart center) operator hoperator htransport hpotential
      coefficient weight (original ∘ chart.symm) hcoefficientMeasurable hweightMeasurable hsmooth
      ellipticity coefficientBound weightBound hellipticity hcoefficientBound hweightBound
      hcoefficient hweight hcoercive hvalueL2 hgradientL2 hsolution
  let model := localWeakCoordinateModel_of_chart original center chart hcenter
    (Metric.ball (chart center) radius) Metric.isOpen_ball
    (convex_ball (chart center) radius).isPreconnected (Metric.mem_ball_self hradius)
    htarget hsmooth driftOperator hlip hpotential value 0 hweak
    (by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (chart center) radius))]
        with point hpoint
      rw [hpoint]
      exact le_rfl) hvalue
  exact ⟨model, rfl⟩

end JSPPenrose.WeakComparison
