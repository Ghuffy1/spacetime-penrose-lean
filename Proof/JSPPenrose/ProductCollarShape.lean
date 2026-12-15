module

public import JSPPenrose.ProductCollarFrame
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Basis.Bilinear

/-!
The actual leaf second fundamental form of the native product collar.
The normal points in the increasing time direction when the lapse is positive.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem metricForm_time_derivative (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {lapse factor : S × ℝ → ℝ} {point : S × ℝ}
    (hlapse : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ lapse point)
    (hfactor : ContMDiffAt model 𝓘(ℝ, ℝ) ∞ factor point)
    {first second : SurfaceVectorField S}
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (first other)) point.1)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (second other)) point.1) :
    mvfderiv (I := model)
      (fun other => metricForm surface data lapse factor other
        (leafLift first other) (leafLift second other)) point (timeField point) =
      2 * deriv (fun time => factor (point.1, time)) point.2 *
        metricForm surface data lapse factor point (leafLift first point) (leafLift second point) := by
  have hmetric := metricForm_apply_smoothAt surface data hlapse hfactor
    (leafLift_smoothAt hfirst) (leafLift_smoothAt hsecond)
  rw [mvfderiv_timeField (hmetric.mdifferentiableAt (by simp))]
  have hfactorSlice : DifferentiableAt ℝ (fun time => factor (point.1, time)) point.2 :=
    ((hfactor.comp point.2 (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt).differentiableAt
      (by simp)
  have hderivative := (((hfactorSlice.hasDerivAt.const_mul 2).exp).mul_const
    (surface.inducedMetric data point.1 (first point.1) (second point.1))).deriv
  have hfunction : (fun time => metricForm surface data lapse factor (point.1, time)
      (leafLift first (point.1, time)) (leafLift second (point.1, time))) =
      (fun time => Real.exp (2 * factor (point.1, time)) *
        surface.inducedMetric data point.1 (first point.1) (second point.1)) := by
    funext time
    simp only [metricForm_apply, leafLift, mul_zero, zero_add]
  rw [hfunction, hderivative, metricForm_apply]
  simp only [leafLift, mul_zero, zero_add]
  ring

theorem connection_time_leaf_pairing (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0)
    (center : S) {point : S × ℝ} (hpoint : point.1 ∈ (chartAt SurfacePoint center).source)
    (first second : Fin 2) :
    metricForm surface data lapse factor point
      (connection surface data lapse factor hlapse hfactor hpositive timeField point
        (leafLift (EmbeddedSurface.surfaceCoordinateVector center first) point))
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center second) point) =
      deriv (fun time => factor (point.1, time)) point.2 *
        metricForm surface data lapse factor point
          (leafLift (EmbeddedSurface.surfaceCoordinateVector center first) point)
          (leafLift (EmbeddedSurface.surfaceCoordinateVector center second) point) := by
  have hfirst := EmbeddedSurface.surfaceCoordinateVector_smoothAt center first hpoint
  have hsecond := EmbeddedSurface.surfaceCoordinateVector_smoothAt center second hpoint
  have hfirstLift := leafLift_smoothAt hfirst
  have hsecondLift := leafLift_smoothAt hsecond
  rw [connection_pairing_eq_koszul surface data lapse factor hlapse hfactor hpositive
    (hfirstLift.mdifferentiableAt (by simp))
    ((timeField_smooth point).mdifferentiableAt (by simp))
    (hsecondLift.mdifferentiableAt (by simp))]
  unfold koszulExpression
  have horthogonal (field : SurfaceVectorField S) :
      (fun other => metricForm surface data lapse factor other
        (timeField other) (leafLift field other)) = 0 := by
    funext other
    change metricForm surface data lapse factor other (timeField other) (leafLift field other) = (0 : ℝ)
    simp only [metricForm_apply, timeField, leafLift, mul_zero, map_zero,
      ContinuousLinearMap.zero_apply, mul_zero, add_zero]
  have horthogonalSymm (field : SurfaceVectorField S) :
      (fun other => metricForm surface data lapse factor other
        (leafLift field other) (timeField other)) = 0 := by
    funext other
    change metricForm surface data lapse factor other (leafLift field other) (timeField other) = (0 : ℝ)
    simp only [metricForm_apply, timeField, leafLift, mul_zero, zero_mul,
      map_zero, mul_zero, add_zero]
  have hsecondTime : VectorField.mlieBracket model
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center second)) timeField point = 0 := by
    rw [VectorField.mlieBracket_swap_apply, time_leafCoordinate_commute center second hpoint, neg_zero]
  simp only [horthogonal, horthogonalSymm, mvfderiv_zero, ContinuousLinearMap.zero_apply]
  rw [metricForm_time_derivative surface data (hlapse point) (hfactor point) hsecond hfirst,
    time_leafCoordinate_commute center first hpoint,
    hsecondTime, leafCoordinates_commute center first second hpoint]
  simp only [map_zero, ContinuousLinearMap.zero_apply, sub_zero, add_zero, zero_add]
  rw [metricForm_symmetric surface data lapse factor point
    (leafLift (EmbeddedSurface.surfaceCoordinateVector center second) point)
    (leafLift (EmbeddedSurface.surfaceCoordinateVector center first) point)]
  ring

def leafSecondFundamentalForm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S × ℝ) :
    SurfaceTangent point.1 →L[ℝ] SurfaceTangent point.1 →L[ℝ] ℝ :=
  (metricForm surface data lapse factor point).bilinearComp
    ((connection surface data lapse factor hlapse hfactor hpositive (normal lapse) point).comp
      (ContinuousLinearMap.inl ℝ (SurfaceTangent point.1) ℝ))
    (ContinuousLinearMap.inl ℝ (SurfaceTangent point.1) ℝ)

theorem leafSecondFundamentalForm_coordinate (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0)
    (center : S) {point : S × ℝ} (hpoint : point.1 ∈ (chartAt SurfacePoint center).source)
    (first second : Fin 2) :
    leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point
      (EmbeddedSurface.surfaceCoordinateVector center first point.1)
      (EmbeddedSurface.surfaceCoordinateVector center second point.1) =
      (deriv (fun time => factor (point.1, time)) point.2 / lapse point) *
        Real.exp (2 * factor point) * surface.inducedMetric data point.1
          (EmbeddedSurface.surfaceCoordinateVector center first point.1)
          (EmbeddedSurface.surfaceCoordinateVector center second point.1) := by
  have hnormal : normal lapse = (fun other => (lapse other)⁻¹) • timeField := by
    funext other
    change ((0 : SurfaceTangent other.1), (lapse other)⁻¹) =
      (lapse other)⁻¹ • ((0 : SurfaceTangent other.1), (1 : ℝ))
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have hleibniz := (connection surface data lapse factor hlapse hfactor hpositive).isCovariantDerivativeOnUniv.leibniz
    ((timeField_smooth point).mdifferentiableAt (by simp))
    (((hlapse point).inv₀ (hpositive point)).mdifferentiableAt (by simp))
  change connection surface data lapse factor hlapse hfactor hpositive
      ((fun other => (lapse other)⁻¹) • timeField) point = _ at hleibniz
  change metricForm surface data lapse factor point
      (connection surface data lapse factor hlapse hfactor hpositive (normal lapse) point
        (leafLift (EmbeddedSurface.surfaceCoordinateVector center first) point))
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center second) point) = _
  rw [hnormal, hleibniz]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
  have horthogonal : metricForm surface data lapse factor point (timeField point)
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center second) point) = 0 := by
    simp [metricForm_apply, timeField, leafLift]
  rw [horthogonal, mul_zero, add_zero]
  change (lapse point)⁻¹ * metricForm surface data lapse factor point
      (connection surface data lapse factor hlapse hfactor hpositive timeField point
        (leafLift (EmbeddedSurface.surfaceCoordinateVector center first) point))
      (leafLift (EmbeddedSurface.surfaceCoordinateVector center second) point) = _
  rw [connection_time_leaf_pairing surface data lapse factor hlapse hfactor hpositive
    center hpoint first second, metricForm_apply]
  simp only [leafLift, mul_zero, zero_add]
  ring

theorem leafSecondFundamentalForm_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S × ℝ)
    (first second : SurfaceTangent point.1) :
    leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point first second =
      (deriv (fun time => factor (point.1, time)) point.2 / lapse point) *
        Real.exp (2 * factor point) * surface.inducedMetric data point.1 first second := by
  classical
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point.1
  have htrivialization : point.1 ∈ trivialization.baseSet := mem_baseSet_trivializationAt _ _ _
  let basis : Module.Basis (Fin 2) ℝ (SurfaceTangent point.1) :=
    trivialization.basisAt (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis htrivialization
  have hcoordinates (index : Fin 2) :
      EmbeddedSurface.surfaceCoordinateVector point.1 index point.1 = basis index := by
    rw [EmbeddedSurface.surfaceCoordinateVector_eq_symmL point.1 index
      (mem_chart_source SurfacePoint point.1)]
    change trivialization.symmL ℝ point.1 (SurfaceCalculus.direction index) = basis index
    simp only [basis, Bundle.Trivialization.basisAt, Module.Basis.map_apply,
      Trivialization.linearEquivAt_symm_apply, Trivialization.symmL_apply trivialization htrivialization,
      SurfaceCalculus.direction, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  have hequality :
      (leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point).toLinearMap₁₂ =
        (((deriv (fun time => factor (point.1, time)) point.2 / lapse point) *
            Real.exp (2 * factor point)) • surface.inducedMetric data point.1).toLinearMap₁₂ := by
    apply LinearMap.ext_basis basis basis
    intro i j
    change leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point
      (basis i) (basis j) = _
    have hcoordinate := leafSecondFundamentalForm_coordinate surface data lapse factor hlapse hfactor
      hpositive point.1 (mem_chart_source SurfacePoint point.1) i j
    rw [hcoordinates i, hcoordinates j] at hcoordinate
    exact hcoordinate
  exact congrArg (fun form : SurfaceTangent point.1 →ₗ[ℝ] SurfaceTangent point.1 →ₗ[ℝ] ℝ =>
    form first second) hequality

theorem leafSecondFundamentalForm_of_evolution (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient : S × ℝ → ℝ)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S × ℝ)
    (hevolution : deriv (fun time => factor (point.1, time)) point.2 =
      -(lapse point * coefficient point)) (first second : SurfaceTangent point.1) :
    leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point first second =
      -coefficient point * metricForm surface data lapse factor point (first, 0) (second, 0) := by
  rw [leafSecondFundamentalForm_apply, hevolution, metricForm_apply]
  simp only [mul_zero, zero_add]
  field_simp [hpositive point] <;> ring

end

end JSPPenrose.ProductCollar
