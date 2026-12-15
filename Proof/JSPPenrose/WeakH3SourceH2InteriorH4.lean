module

public import JSPPenrose.SourceH2Iterated
public import JSPPenrose.InteriorH4FromSourceH2

/-!
The regularized source H2 construction and the higher linear interior
estimate are composed here. The input Hessian and third fields are genuine
weak derivatives and L2 data. Their L6 input is derived on a smaller ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.WeakRegularizedSource

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

/-- A C1 regularized weak solution with actual H3 fields has an H4
derivative family on every compact subregion of the smaller source ball. -/
theorem exists_interior_H4_of_C1_and_weak_H3
    (operator : FullEllipticOp 3)
    (hfirstCoefficient : IsC1Coeff operator.toEllipticCoeff)
    (hprincipal : IsWkInftyCoeff operator.toEllipticCoeff 3)
    (hlower : IsWkInftyLower operator 2)
    (base : SpatialPoint) {sourceRadius outerRadius : ℝ}
    (hsourceRadius : 0 < sourceRadius) (hradii : sourceRadius < outerRadius)
    (target : Set SpatialPoint) (htarget : IsCompact target)
    (hsubset : target ⊆ ball base sourceRadius)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 2 forcing point)
    (hfunction : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ 1 function point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (ball base outerRadius) (partialD first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (ball base outerRadius) (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2 (volume.restrict (ball base outerRadius)))
    (hthirdL2 : ∀ first second direction,
      MemLp (third first second direction) 2 (volume.restrict (ball base outerRadius)))
    (hcoercive : ∀ point ∈ closedBall base outerRadius, ∀ value : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0)
    (hsolution : LocalWeakSol (ball base sourceRadius) operator.a operator.b operator.c
      (RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale)
      function (fun index => partialD index function)) :
    ∃ functionClass : L2D target,
      (functionClass : SpatialPoint → ℝ) =ᵐ[volume.restrict target] function ∧
      ∃ derivatives : HasIteratedWeakDerivOn target 4 functionClass,
        ∃ bound : ℝ, 0 ≤ bound ∧ IteratedL2Bound derivatives bound := by
  let region := ball base sourceRadius
  let source := RegularizedNorm.weightedCoordinateSource coefficient weight regularizer forcing function scale
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono ball_subset_closedBall).trans_lt (isCompact_closedBall base sourceRadius).measure_lt_top⟩
  obtain ⟨sourceData⟩ := coordinate_source_H2_of_C1_and_weak_H3 base hsourceRadius hradii
    coefficient weight regularizer forcing function hcoefficient hweight hregularizer hforcing hfunction
    hessian third hhessian hthird hhessianL2 hthirdL2 hcoercive hregularizerNonzero scale hscale
  obtain ⟨hsource, sourceDerivatives, sourceBound, hsourceBound, hsourceDerivativeBound⟩ :=
    exists_iterated_H2_of_scalarH2Data region isOpen_ball source sourceData
  have hball : region ⊆ closedBall base outerRadius :=
    (ball_subset_ball hradii.le).trans ball_subset_closedBall
  have hfunctionOn : ContDiffOn ℝ 1 function region :=
    fun point hp => (hfunction point (hball hp)).contDiffWithinAt
  have hfunctionMem : MemLp function 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base outerRadius)
      hball (fun point hp => (hfunction point hp).continuousAt.continuousWithinAt) 2
  have hgradientMem (index : SpatialIndex) : MemLp (partialD index function) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base outerRadius)
      hball (fun point hp => (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).continuousWithinAt) 2
  let U : H1amb region := WithLp.toLp 2 (Fin.cons (hfunctionMem.toLp function)
    (fun index => (hgradientMem index).toLp (partialD index function)))
  have hlocal : IsLocalWeakSolution operator region U (hsource.toLp source) :=
    isLocalWeakSolution_of_localWeakSol operator hfunctionMem hgradientMem hsource
      (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball hfunctionOn) hsolution
  obtain ⟨constant, hconstant, hestimate⟩ := exists_uniform_interior_H4_from_source_H2 operator
    isOpen_ball htarget hsubset hfirstCoefficient hprincipal hlower
  obtain ⟨derivatives, hbound⟩ := hestimate U (hsource.toLp source) sourceBound sourceDerivatives
    hsourceDerivativeBound hlocal
  let functionClass : L2D target := restrictL2 (Ω := target) (extendL2 isOpen_ball.measurableSet (U 0))
  have hfunctionClass : (functionClass : SpatialPoint → ℝ) =ᵐ[volume.restrict target] function := by
    have hrepresentative := coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
      htarget.isClosed.measurableSet hsubset (U 0)
    have hzero : U 0 = hfunctionMem.toLp function := rfl
    rw [hzero] at hrepresentative
    exact hrepresentative.trans (ae_restrict_of_ae_restrict_of_subset hsubset hfunctionMem.coeFn_toLp)
  exact ⟨functionClass, hfunctionClass, derivatives, constant * (sourceBound + ‖U 0‖),
    mul_nonneg hconstant (add_nonneg hsourceBound (norm_nonneg _)), hbound⟩

end JSPPenrose.WeakRegularizedSource
