module

public import JSPPenrose.CofinalScalarWeakSolution
public import JSPPenrose.InteriorC1ToC2
public import JSPPenrose.ShiftedBoundaryC1ToC2
public import JSPPenrose.ShearedWeakEquationClassical

/-!
Global intrinsic C2 regularity of the same scalar obtained by C1 exhaustion.
The local boundary input consists of genuine third weak derivatives and
second tangential weak equations for the homogeneous correction. The
principal matrix and shifted source are the actual sheared geometric data.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryScalarPatch

def regularityMetric {data : SmoothInitialData M} (patch : BoundaryScalarPatch data) : TensorField :=
  BoundaryShear.pulledBackMetric 0 patch.coefficient
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data)

def correctedScalar {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (function lift : M → ℝ) : SpatialPoint → ℝ :=
  fun point => function (patch.coordinates.parametrization point) - lift (patch.coordinates.parametrization point)

def regularityWeight {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (coefficient : M → ℝ) : SpatialPoint → ℝ :=
  fun point => Real.sqrt (patch.regularityMetric point).det * coefficient (patch.coordinates.parametrization point)

def regularityForcing {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (forcing lift : M → ℝ) : SpatialPoint → ℝ :=
  fun point => Real.sqrt (patch.regularityMetric point).det *
    (forcing (patch.coordinates.parametrization point) + data.laplacian lift (patch.coordinates.parametrization point))

theorem scalar_contDiffWithinAt_of_contMDiff
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    {order : ℕ∞ω} (horder : order ≤ ∞) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) order function)
    {point : SpatialPoint} (hpoint : point ∈ ball patch.base patch.radius ∩ closedUpperHalfSpace 0) :
    ContDiffWithinAt ℝ order (function ∘ patch.coordinates.parametrization)
      (closedUpperHalfSpace (0 : SpatialIndex)) point := by
  have htarget : point ∈ patch.coordinates.target := by
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hpoint.2
  have hcomposition : ContDiffOn ℝ order (function ∘ patch.coordinates.parametrization)
      patch.coordinates.target :=
    (hfunction.comp_contMDiffOn (patch.coordinates.parametrization_smooth.of_le horder)).contDiffOn
  exact (hcomposition point htarget).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem
      (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hpoint.1)) self_mem_nhdsWithin)
      (fun _ hother => ⟨ball_subset_closedBall hother.1, by
        simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hother.2⟩))

theorem regularityMetric_smooth_and_positive
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    {radius : ℝ} (hradius : radius ≤ patch.radius) :
    (∀ point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ patch.regularityMetric (closedUpperHalfSpace (0 : SpatialIndex)) point) ∧
    ∀ point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      (patch.regularityMetric point).PosDef := by
  have hsource (point : SpatialPoint)
      (hpoint : point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :
      point ∈ patch.change.source :=
    patch.closedBall_subset_source (closedBall_subset_closedBall
      (hradius.trans patch.radius_le_outerRadius) hpoint.1)
  have hregular (point : SpatialPoint)
      (hpoint : point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :
      ContDiffAt ℝ ∞ patch.coefficient point :=
    (patch.coefficient_smooth point (hsource point hpoint)).contDiffAt
      (patch.change.open_source.mem_nhds (hsource point hpoint))
  have htarget (point : SpatialPoint)
      (hpoint : point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :
      BoundaryShear.shearMap 0 patch.coefficient point ∈
        (extChartAt (𝓡∂ 3) patch.center.val).target := by
    rw [BoundaryScalarPatch.coefficient, ← patch.formula]
    apply patch.maps_halfSpace
    refine ⟨hsource point hpoint, ?_⟩
    simpa only [range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using hpoint.2
  constructor
  · intro point hpoint
    have h := BoundaryPoint.pulledBackBoundaryMetric_contDiffWithinAt patch.center data
      patch.coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
      (hregular point hpoint) (htarget point hpoint)
    simpa only [regularityMetric, range_modelWithCornersEuclideanHalfSpace, closedUpperHalfSpace] using h
  · intro point hpoint
    exact BoundaryPoint.pulledBackBoundaryMetric_posDef patch.center data patch.coefficient
      (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart patch.coefficient patch.change patch.formula
        patch.forward_smooth patch.inverse_smooth (hsource point hpoint)
        ((hregular point hpoint).differentiableAt (by simp)))

end BoundaryScalarPatch

/-- Local weak data for the corrected scalar. The source is evaluated at the
raw scalar after adding back the fixed lift. -/
structure BoundaryScalarBootstrapInput (data : SmoothInitialData M)
    (function coefficient regularizer forcing lift : M → ℝ)
    (center : BoundaryPoint M) where
  patch : BoundaryScalarPatch data
  center_eq : patch.center = center
  innerRadius : ℝ
  radius : ℝ
  middleRadius : ℝ
  outerRadius : ℝ
  inner_pos : 0 < innerRadius
  inner_lt : innerRadius < radius
  radius_lt : radius < middleRadius
  middle_lt : middleRadius < outerRadius
  outer_lt : outerRadius < patch.radius
  operator : FullEllipticOp 3
  operator_lipschitz : IsLipCoeff operator.toEllipticCoeff
  transport_zero : operator.b = fun _ _ => 0
  zeroth_zero : operator.c = fun _ => 0
  operator_eq : ∀ point ∈ ball patch.base middleRadius,
    operator.a point = reflectedMatrix 0 (transposedWeightedInverseMetric patch.regularityMetric) point
  hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ
  third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ
  hessian_weak : ∀ first, HasWeakGradOn (openUpperHalfBall 0 patch.base outerRadius)
    (withinPartial 0 first (patch.correctedScalar function lift)) (hessian first)
  third_weak : ∀ first second, HasWeakGradOn (openUpperHalfBall 0 patch.base outerRadius)
    (hessian first second) (third first second)
  hessian_L2 : ∀ first second, MemLp (hessian first second) 2
    (volume.restrict (openUpperHalfBall 0 patch.base outerRadius))
  third_L2 : ∀ first second direction, MemLp (third first second direction) 2
    (volume.restrict (openUpperHalfBall 0 patch.base outerRadius))
  corrected_equation : LocalWeakSol (openUpperHalfBall 0 patch.base middleRadius)
    operator.a operator.b operator.c
    (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
      (fun point => (patch.regularityMetric point)⁻¹) (patch.regularityWeight coefficient)
      (regularizer ∘ patch.coordinates.parametrization) (patch.regularityForcing forcing lift)
      (lift ∘ patch.coordinates.parametrization) (patch.correctedScalar function lift) 1)
    (patch.correctedScalar function lift)
    (fun index => withinPartial 0 index (patch.correctedScalar function lift))
  second_equation : ∀ first second, first ≠ 0 → second ≠ 0 →
    ∃ secondPartial : L2D (ball patch.base middleRadius),
      ∃ secondGradient : SpatialIndex → L2D (ball patch.base middleRadius),
        ∃ secondSource : L2D (ball patch.base middleRadius),
          IsLocalWeakSolution operator (ball patch.base middleRadius)
            (WithLp.toLp 2 (Fin.cons secondPartial secondGradient) : H1amb (ball patch.base middleRadius))
            secondSource ∧
          ∀ direction, (secondGradient direction : SpatialPoint → ℝ)
            =ᵐ[volume.restrict (openUpperHalfBall 0 patch.base radius)] third second first direction

namespace BoundaryScalarBootstrapInput

theorem corrected_contDiffWithinAt_two
    {data : SmoothInitialData M} {function coefficient regularizer forcing lift : M → ℝ}
    {center : BoundaryPoint M}
    (input : BoundaryScalarBootstrapInput data function coefficient regularizer forcing lift center)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point) :
    ∀ point ∈ ball input.patch.base input.innerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 2 (input.patch.correctedScalar function lift)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
  let patch := input.patch
  let compact := closedBall patch.base input.outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  obtain ⟨hmetric, hpositive⟩ := patch.regularityMetric_smooth_and_positive input.outer_lt.le
  have hball (point : SpatialPoint) (hpoint : point ∈ compact) :
      point ∈ ball patch.base patch.radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
    ⟨closedBall_subset_ball input.outer_lt hpoint.1, hpoint.2⟩
  have hscalar {order : ℕ∞ω} (horder : order ≤ ∞) (value : M → ℝ)
      (hvalue : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) order value)
      (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ order (value ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    patch.scalar_contDiffWithinAt_of_contMDiff horder value hvalue (hball point hpoint)
  have hinverse (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (fun other => (patch.regularityMetric other)⁻¹)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (contDiffWithinAt_tensor_inverse (hmetric point hpoint) (hpositive point hpoint).det_pos.ne').of_le
      (by simp)
  have hdensity (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ ∞ (fun other => Real.sqrt (patch.regularityMetric other).det)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have hdet := contDiffWithinAt_tensor_det (fun first second =>
      (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hmetric point hpoint))
    exact hdet.sqrt (hpositive point hpoint).det_pos.ne'
  have hprincipal (row column : SpatialIndex) (point : SpatialPoint)
      (hpoint : point ∈ closedBall patch.base input.radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :
      ContDiffWithinAt ℝ 3
        (fun other => transposedWeightedInverseMetric patch.regularityMetric other row column)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
    have houterPoint : point ∈ compact :=
      ⟨closedBall_subset_closedBall (input.radius_lt.trans input.middle_lt).le hpoint.1, hpoint.2⟩
    exact ((tensorEntryMap column row).contDiff.contDiffAt.comp_contDiffWithinAt point
      (weightedInverseMetric_contDiffWithinAt (hmetric point houterPoint)
        (hpositive point houterPoint).det_pos)).of_le (by simp)
  have hprincipalPositive (point : SpatialPoint)
      (hpoint : point ∈ closedBall patch.base input.radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :
      input.operator.lam ≤ transposedWeightedInverseMetric patch.regularityMetric point 0 0 := by
    have hbound := le_of_ae_le_of_continuous
      (input.operator_lipschitz.lipschitzWith 0 0).continuous
      (input.operator.toEllipticCoeff.lam_le_diag 0) point
    have hequal := congrArg (fun matrix : CovariantTensor => matrix 0 0)
      (input.operator_eq point (closedBall_subset_ball input.radius_lt hpoint.1))
    rw [reflectedMatrix, signedExtension_of_nonneg 0 _ _
      (show 0 ≤ point (0 : SpatialIndex) from hpoint.2)] at hequal
    exact hequal ▸ hbound
  have hlaplacian : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian lift) :=
    fun point => data.laplacian_smoothAt (hlift.contMDiffAt (x := point))
  have hweight (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (patch.regularityWeight coefficient)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((hdensity point hpoint).mul (hscalar le_rfl coefficient hcoefficient point hpoint)).of_le (by simp)
  have hregularizerCoordinate (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (regularizer ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hscalar le_rfl regularizer hregularizer point hpoint).of_le (by simp)
  have hforcingCoordinate (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (patch.regularityForcing forcing lift)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    ((hdensity point hpoint).mul ((hscalar le_rfl forcing hforcing point hpoint).add
      (hscalar le_rfl (data.laplacian lift) hlaplacian point hpoint))).of_le (by simp)
  have hliftCoordinate (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 3 (lift ∘ patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hscalar le_rfl lift hlift point hpoint).of_le (by simp)
  have hcorrected (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (patch.correctedScalar function lift)
        (closedUpperHalfSpace (0 : SpatialIndex)) point :=
    (hscalar (by simp) function hfunction point hpoint).sub
      ((hscalar le_rfl lift hlift point hpoint).of_le (by simp))
  have hcoercive (point : SpatialPoint) (hpoint : point ∈ compact) (value : SpatialPoint) :
      0 ≤ ⟪Elliptic.matrixCLM ((patch.regularityMetric point)⁻¹) value, value⟫ := by
    by_cases hzero : value = 0
    · simp [hzero]
    · exact (coordinatePrincipal_positive (hpositive point hpoint) value hzero).le
  exact BoundaryH4.contDiffWithinAt_two_of_C1_shifted_semilinear_and_second_equations
    input.operator input.operator_lipschitz input.transport_zero input.zeroth_zero
    0 patch.base patch.base_normal input.inner_pos input.inner_lt input.radius_lt input.middle_lt
    (transposedWeightedInverseMetric patch.regularityMetric) (fun point => (patch.regularityMetric point)⁻¹)
    (patch.regularityWeight coefficient) (regularizer ∘ patch.coordinates.parametrization)
    (patch.regularityForcing forcing lift) (lift ∘ patch.coordinates.parametrization)
    (patch.correctedScalar function lift) hprincipal input.operator.lam input.operator.lam_pos
    hprincipalPositive input.operator_eq hinverse hweight hregularizerCoordinate hforcingCoordinate
    hliftCoordinate hcorrected input.hessian input.third input.hessian_weak input.third_weak
    input.hessian_L2 input.third_L2 hcoercive
    (fun point _ => (hregularizerPositive (patch.coordinates.parametrization point)).ne')
    1 one_ne_zero input.corrected_equation input.second_equation

theorem raw_contDiffWithinAt_two
    {data : SmoothInitialData M} {function coefficient regularizer forcing lift : M → ℝ}
    {center : BoundaryPoint M}
    (input : BoundaryScalarBootstrapInput data function coefficient regularizer forcing lift center)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point) :
    ∀ point ∈ ball input.patch.base input.innerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 2 (function ∘ input.patch.coordinates.parametrization)
        (closedUpperHalfSpace (0 : SpatialIndex)) point := by
  have hcorrected := input.corrected_contDiffWithinAt_two hfunction hcoefficient hregularizer
    hforcing hlift hregularizerPositive
  have hinnerPatch : input.innerRadius < input.patch.radius :=
    ((input.inner_lt.trans input.radius_lt).trans input.middle_lt).trans input.outer_lt
  intro point hpoint
  have hliftPoint := input.patch.scalar_contDiffWithinAt_of_contMDiff
    (order := 2) (by simp) lift (hlift.of_le (by simp))
    ⟨ball_subset_ball hinnerPatch.le hpoint.1, hpoint.2⟩
  have hraw := (hcorrected point hpoint).add hliftPoint
  simpa only [BoundaryScalarPatch.correctedScalar, Function.comp_def, sub_add_cancel] using hraw

theorem scalar_contMDiffAt_center
    {data : SmoothInitialData M} {function coefficient regularizer forcing lift : M → ℝ}
    {center : BoundaryPoint M}
    (input : BoundaryScalarBootstrapInput data function coefficient regularizer forcing lift center)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function center.val := by
  let smaller := input.innerRadius / 2
  have hsmaller : 0 < smaller := half_pos input.inner_pos
  have hsmallerInner : smaller < input.innerRadius := half_lt_self input.inner_pos
  have hscalar : ContDiffOn ℝ 2 (function ∘ input.patch.coordinates.parametrization)
      (closedBall input.patch.base smaller ∩ input.patch.coordinates.modelDomain) := by
    intro point hpoint
    have hhalf : point ∈ closedUpperHalfSpace (0 : SpatialIndex) := by
      simpa only [BoundaryScalarPatch.coordinates, range_modelWithCornersEuclideanHalfSpace,
        closedUpperHalfSpace] using hpoint.2
    exact (input.raw_contDiffWithinAt_two hfunction hcoefficient hregularizer hforcing hlift
      hregularizerPositive point ⟨closedBall_subset_ball hsmallerInner hpoint.1, hhalf⟩).mono
      (fun _ h => by
        simpa only [BoundaryScalarPatch.coordinates, range_modelWithCornersEuclideanHalfSpace,
          closedUpperHalfSpace] using h.2)
  have hcoordinate : input.patch.coordinates.coordinate input.patch.center.val = input.patch.base := by
    change input.patch.change.symm
      (extChartAt (𝓡∂ 3) input.patch.center.val input.patch.center.val) = input.patch.base
    exact input.patch.inverse_base
  have hcenter := input.patch.coordinates.scalar_contMDiffAt_of_closedBall
    function input.patch.base smaller hscalar input.patch.coordinates.center_mem_domain
    (by
      change input.patch.coordinates.coordinate input.patch.center.val ∈ ball input.patch.base smaller
      rw [hcoordinate]
      exact mem_ball_self hsmaller)
  change ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function input.patch.center.val at hcenter
  simpa only [input.center_eq] using hcenter

end BoundaryScalarBootstrapInput

theorem LocalScalarWeakEquations.classical_of_boundary_bootstrap
    (data : SmoothInitialData M) (function coefficient regularizer forcing lift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hweak : LocalScalarWeakEquations data function coefficient regularizer forcing)
    (hboundary : ∀ center : BoundaryPoint M,
      Nonempty (BoundaryScalarBootstrapInput data function coefficient regularizer forcing lift center)) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function ∧
      ∀ point, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian function point =
          data.regularizedLaplacianSource function coefficient regularizer forcing point := by
  have hinterior := LocalScalarWeakEquations.interior_classical_equation
    data function coefficient regularizer forcing hfunction hcoefficient hregularizer hforcing
    hregularizerPositive hweak
  constructor
  · intro point
    rcases (𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint point with hpoint | hpoint
    · exact (hinterior point hpoint).1
    · let center : BoundaryPoint M := ⟨point, hpoint⟩
      obtain ⟨input⟩ := hboundary center
      exact input.scalar_contMDiffAt_center hfunction hcoefficient hregularizer hforcing hlift
        hregularizerPositive
  · exact fun point hpoint => (hinterior point hpoint).2

theorem exists_C2_limit_of_cofinal_classical_scalar_solutions_with_boundary_bootstrap
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficient regularizer forcing lift : M → ℝ)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hregular : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point =
        data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1)
    (tailBound : M → ℝ) (htailContinuous : Continuous tailBound)
    (htail : ∀ index point, point ∈ domain index → |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0))
    (hboundaryBootstrap : ∀ candidate : M → ℝ,
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 candidate →
      LocalScalarWeakEquations data candidate coefficient regularizer forcing →
      (∀ point : BoundaryPoint M,
        mvfderiv (I := 𝓡∂ 3) candidate point.val (data.boundaryUnitNormal.value point) = -1) →
      ∀ center : BoundaryPoint M,
        Nonempty (BoundaryScalarBootstrapInput data candidate coefficient regularizer forcing lift center)) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
        TendstoLocallyUniformly
          (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
          limit atTop ∧
        (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
          atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
        (∀ patch,
          TendstoUniformlyOn
            (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm)
            (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) atTop (region patch) ∧
          TendstoUniformlyOn
            (fun index => fderivWithin ℝ
              (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            atTop (region patch)) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto limit (cocompact M) (𝓝 0) ∧
        (∀ point, |limit point| ≤ tailBound point) ∧
        LocalScalarWeakEquations data limit coefficient regularizer forcing ∧
        (∀ point, (𝓡∂ 3).IsInteriorPoint point →
          -data.laplacian limit point = data.regularizedLaplacianSource limit coefficient regularizer forcing point) := by
  obtain ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
      subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate,
      hnormal, hdecay, hbound, hweak⟩ :=
    exists_C1_weak_limit_of_cofinal_classical_scalar_solutions endChart data
      coefficient regularizer forcing lift hcoefficient hregularizer hforcing hlift hregularizerPositive
      hliftNeumann domain sequence hcofinal hregular hequation hneumann tailBound htailContinuous htail htailDecay
  obtain ⟨hlimitC2, hpointwise⟩ := LocalScalarWeakEquations.classical_of_boundary_bootstrap
    data limit coefficient regularizer forcing lift hlimit hcoefficient hregularizer hforcing hlift
    hregularizerPositive hweak (hboundaryBootstrap limit hlimit hweak hnormal)
  exact ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
    subsequence, hsubsequence, limit, hlimitC2, hlocal, hintrinsic, hcoordinate,
    hnormal, hdecay, hbound, hweak, hpointwise⟩

end

end JSPPenrose
