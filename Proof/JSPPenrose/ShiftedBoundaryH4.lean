module

public import JSPPenrose.BoundaryH4Assembly
public import JSPPenrose.ShiftedHalfBallSourceH2
public import JSPPenrose.WeakHopfC1

/-!
The homogeneous-Neumann unknown has a source evaluated at
function + scale * lift. The fixed lift is one-sided C3, and the source
forcing includes its fixed Laplacian correction. Source H2 and the lower
derivatives of the H4 assembly follow from genuine H3 data of the unknown.
The second tangential weak equations remain explicit inputs.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryH4

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource

theorem exists_H4_of_oneSided_C1_shifted_semilinear_and_H3
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius middleRadius outerRadius : ℝ}
    (hradius : 0 < radius) (hmiddle : radius < middleRadius) (houter : middleRadius < outerRadius)
    (principal coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hprincipal : ∀ row column, ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 (fun other => principal other row column)
        (closedUpperHalfSpace normal) point)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hpositive : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ellipticity ≤ principal point normal normal)
    (hoperator_eq : ∀ point ∈ ball base middleRadius,
      operator.a point = reflectedMatrix normal principal point)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace normal) point)
    (hlift : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 3 lift (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (withinPartial normal first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hthirdL2 : ∀ first second direction, MemLp (third first second direction) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hcoercive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0)
    (hsolution : LocalWeakSol (openUpperHalfBall normal base middleRadius)
      operator.a operator.b operator.c
      (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing lift function scale)
      function (fun index => withinPartial normal index function))
    (hsecondEquation : ∀ first second, first ≠ normal → second ≠ normal →
      ∃ secondPartial : L2D (ball base middleRadius),
        ∃ secondGradient : SpatialIndex → L2D (ball base middleRadius),
          ∃ secondSource : L2D (ball base middleRadius),
            IsLocalWeakSolution operator (ball base middleRadius)
              (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball base middleRadius))
              secondSource ∧
            ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
              =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] third second first direction) :
    ∃ functionClass : L2D (openUpperHalfBall normal base radius),
      (functionClass : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] function ∧
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) 4 functionClass) := by
  let upper := openUpperHalfBall normal base radius
  let middle := openUpperHalfBall normal base middleRadius
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace normal
  have hopen : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hsubsetMiddle : upper ⊆ middle := inter_subset_inter_left _ (ball_subset_ball hmiddle.le)
  have hsubsetOuter : upper ⊆ openUpperHalfBall normal base outerRadius :=
    inter_subset_inter_left _ (ball_subset_ball (hmiddle.trans houter).le)
  have hsubsetCompact : upper ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall (ball_subset_ball (hmiddle.trans houter).le hpoint.1), ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hfunctionMem : MemLp function 2 (volume.restrict upper) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubsetCompact
      (fun point hp => (hfunction point hp).continuousWithinAt.mono inter_subset_right) 2
  have hgradientContinuous (index : SpatialIndex) :
      ContinuousOn (withinPartial normal index function) compact := by
    intro point hp
    exact (((hfunction point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hgradientMem (index : SpatialIndex) :
      MemLp (withinPartial normal index function) 2 (volume.restrict upper) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubsetCompact
      (hgradientContinuous index) 2
  have hhessianMem (first second : SpatialIndex) :
      MemLp (hessian first second) 2 (volume.restrict upper) :=
    (hhessianL2 first second).mono_measure (Measure.restrict_mono hsubsetOuter le_rfl)
  have hthirdMem (first second direction : SpatialIndex) :
      MemLp (third first second direction) 2 (volume.restrict upper) :=
    (hthirdL2 first second direction).mono_measure (Measure.restrict_mono hsubsetOuter le_rfl)
  let functionClass := hfunctionMem.toLp function
  let gradientClass (index : SpatialIndex) := (hgradientMem index).toLp (withinPartial normal index function)
  let hessianClass (first second : SpatialIndex) := (hhessianMem second first).toLp (hessian second first)
  let thirdClass (direction first second : SpatialIndex) :=
    (hthirdMem second first direction).toLp (third second first direction)
  have hfunctionOn : ContDiffOn ℝ 1 function upper := by
    intro point hp
    exact ((hfunction point (hsubsetCompact hp)).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal hp.2)).contDiffWithinAt
  have hfirstClass (index : SpatialIndex) : HasWeakDerivOn upper index functionClass (gradientClass index) := by
    apply JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hfunctionMem hgradientMem
    have hweak := hasWeakGradOn_of_coordinate_contDiffOn hopen hfunctionOn
    apply hweak.congr_ae Filter.EventuallyEq.rfl
    intro direction
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact (withinPartial_eq_partialDerivative normal direction function hp.2).symm
  have hhessianClass (direction row : SpatialIndex) :
      HasWeakDerivOn upper direction (gradientClass row) (hessianClass direction row) :=
    JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp (hgradientMem row)
      (fun direction => hhessianMem row direction) ((hhessian row).mono hsubsetOuter) direction
  have hthirdClass (direction first second : SpatialIndex) :
      HasWeakDerivOn upper direction (hessianClass first second) (thirdClass direction first second) :=
    JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp (hhessianMem second first)
      (fun direction => hthirdMem second first direction) ((hthird second first).mono hsubsetOuter) direction
  let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace normal)
    coefficient weight regularizer forcing lift function scale
  obtain ⟨sourceData⟩ := shifted_coordinate_source_H2_of_C1Within_and_weak_H3 normal base hbase
    hradius (hmiddle.trans houter) coefficient weight regularizer forcing lift function
    hcoefficient hweight hregularizer hforcing hlift hfunction hessian third hhessian hthird
    hhessianL2 hthirdL2 hcoercive hregularizerNonzero scale hscale
  let : IsFiniteMeasure (volume.restrict upper) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubsetCompact).trans_lt hcompact.measure_lt_top⟩
  have hsourceMem : MemLp source 2 (volume.restrict upper) :=
    sourceData.value_top.mono_exponent (by simp)
  let sourceClass := hsourceMem.toLp source
  let classSourceData : ScalarH2Data upper hopen (sourceClass : SpatialPoint → ℝ) := {
    derivative := sourceData.derivative
    secondDerivative := sourceData.secondDerivative
    value_top := sourceData.value_top.ae_eq hsourceMem.coeFn_toLp.symm
    weak_derivative := sourceData.weak_derivative.congr_ae hsourceMem.coeFn_toLp.symm Filter.EventuallyEq.rfl
    derivative_six := sourceData.derivative_six
    weak_second := sourceData.weak_second
    second_two := sourceData.second_two
  }
  have hsolutionUpper : LocalWeakSol upper operator.a operator.b operator.c source
      function (fun index => withinPartial normal index function) :=
    WeakComparison.localWeakSol_restrict hsubsetMiddle hsolution
  have hclassSolution : LocalWeakSol upper operator.a (fun _ _ => 0) (fun _ => 0)
      sourceClass functionClass (fun index => gradientClass index) := by
    have h := JSPPenrose.localWeakSol_congr_representatives operator hfunctionMem.coeFn_toLp.symm
      hsourceMem.coeFn_toLp.symm (fun index => (hgradientMem index).coeFn_toLp.symm) hsolutionUpper
    simpa only [htransport, hzeroth] using h
  refine ⟨functionClass, hfunctionMem.coeFn_toLp, ?_⟩
  apply exists_iterated_H4_of_reflected_scalarH2Data operator hoperator normal base hbase
    radius middleRadius hradius.le hmiddle principal hprincipal ellipticity hellipticity hpositive hoperator_eq
    functionClass sourceClass classSourceData gradientClass hessianClass thirdClass
    hfirstClass hhessianClass hthirdClass hclassSolution
  intro first second hfirst hsecond
  obtain ⟨secondPartial, secondGradient, secondSource, hweak, hagree⟩ :=
    hsecondEquation first second hfirst hsecond
  refine ⟨secondPartial, secondGradient, secondSource, hweak, ?_⟩
  intro direction
  exact (hagree direction).trans (hthirdMem second first direction).coeFn_toLp.symm

end JSPPenrose.BoundaryH4
