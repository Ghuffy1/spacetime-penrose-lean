module

public import JSPPenrose.BoundaryScalarDerivative
public import JSPPenrose.CoordinateDrift

/-!
The coordinate metric extends continuously to the original boundary by
using the inverse differential within the model half-space. Its values
agree with the interior coordinate metric and remain positive definite.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold Matrix Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinateVector_smoothAt (center : BoundaryPoint M) (index : SpatialIndex)
    {point : M} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).source) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other
        ((interiorSmoothCoordinateChart center.val).coordinateVector index other)) point := by
  have hchart : point ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
    simpa only [extChartAt_source] using hpoint
  have hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
      (extChartAt (𝓡∂ 3) center.val) point := contMDiffAt_extChartAt' hchart
  exact (constantSpatialVector_smooth (spatialDirection index)
    ((extChartAt (𝓡∂ 3) center.val) point)).mpullback_vectorField_preimage
      hsmooth (isInvertible_mfderiv_extChartAt hpoint) (by simp)

theorem coordinateVector_eq_inverseWithin (center : BoundaryPoint M) (index : SpatialIndex)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    (interiorSmoothCoordinateChart center.val).coordinateVector index
        ((extChartAt (𝓡∂ 3) center.val).symm point) =
      inverseDifferentialWithin center point (spatialDirection index) := by
  change (mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) (extChartAt (𝓡∂ 3) center.val)
    ((extChartAt (𝓡∂ 3) center.val).symm point)).inverse (spatialDirection index) = _
  apply (isInvertible_mfderiv_extChartAt
    ((extChartAt (𝓡∂ 3) center.val).map_target hpoint)).inverse_apply_eq.mpr
  exact (congrArg (fun derivative => derivative (spatialDirection index))
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hpoint)).symm

def metricInBoundaryCoordinates (center : BoundaryPoint M) (data : SmoothInitialData M) :
    TensorField := fun point i j =>
  data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point)
    (inverseDifferentialWithin center point (spatialDirection i))
    (inverseDifferentialWithin center point (spatialDirection j))

theorem metricInBoundaryCoordinates_eq_interior (center : BoundaryPoint M)
    (data : SmoothInitialData M) {point : SpatialPoint}
    (hpoint : point ∈ (interiorSmoothCoordinateChart center.val).chart.target) :
    metricInBoundaryCoordinates center data point =
      (interiorSmoothCoordinateChart center.val).metricInCoordinates data point := by
  have htarget : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    apply interior_subset
    simpa only [interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hpoint
  ext i j
  exact congrArg₂ (fun first second =>
    data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point) first second)
      ((coordinateVector_eq_inverseWithin center i htarget).symm.trans
        ((interiorSmoothCoordinateChart center.val).coordinateVector_in_chart i hpoint))
      ((coordinateVector_eq_inverseWithin center j htarget).symm.trans
        ((interiorSmoothCoordinateChart center.val).coordinateVector_in_chart j hpoint))

theorem metricInBoundaryCoordinates_contDiffOn (center : BoundaryPoint M)
    (data : SmoothInitialData M) :
    ContDiffOn ℝ ∞ (metricInBoundaryCoordinates center data)
      (extChartAt (𝓡∂ 3) center.val).target := by
  let : RiemannianBundle (SpatialTangent : M → Type _) :=
    ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint
      (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have hentry : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point =>
      data.metric.inner point
        ((interiorSmoothCoordinateChart center.val).coordinateVector i point)
        ((interiorSmoothCoordinateChart center.val).coordinateVector j point))
      (extChartAt (𝓡∂ 3) center.val).source := by
    intro point hpoint
    exact ((coordinateVector_smoothAt center i hpoint).inner_bundle
      (coordinateVector_smoothAt center j hpoint)).contMDiffWithinAt
  have hcomposed := hentry.comp
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center.val)
    (fun point hpoint => (extChartAt (𝓡∂ 3) center.val).map_target hpoint)
  rw [contMDiffOn_iff_contDiffOn] at hcomposed
  apply hcomposed.congr
  intro other hother
  exact congrArg₂ (fun first second =>
    data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm other) first second)
    (coordinateVector_eq_inverseWithin center i hother).symm
    (coordinateVector_eq_inverseWithin center j hother).symm

theorem metricInBoundaryCoordinates_continuousOn (center : BoundaryPoint M)
    (data : SmoothInitialData M) :
    ContinuousOn (metricInBoundaryCoordinates center data)
      (extChartAt (𝓡∂ 3) center.val).target :=
  (metricInBoundaryCoordinates_contDiffOn center data).continuousOn

theorem metricInBoundaryCoordinates_posDef (center : BoundaryPoint M)
    (data : SmoothInitialData M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    (metricInBoundaryCoordinates center data point).PosDef := by
  let derivative := inverseDifferentialWithin center point
  let form := (data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point)).toBilinForm.comp
    derivative.toLinearMap derivative.toLinearMap
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hinjective : Function.Injective derivative :=
    (isInvertible_mfderivWithin_extChartAt_symm hpoint).injective
  have hsymm : form.IsSymm := ⟨fun first second => data.metric.symm _ _ _⟩
  have hpositive : form.toQuadraticMap.PosDef := by
    intro vector hvector
    change 0 < data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point)
      (derivative vector) (derivative vector)
    apply data.metric.pos
    intro hzero
    apply hvector
    exact hinjective (hzero.trans (map_zero derivative).symm)
  have hmatrix :=
    (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix basis form hsymm).mp hpositive
  have hcoordinates : form.toMatrix basis = metricInBoundaryCoordinates center data point := by
    ext i j
    simp [form, basis, derivative, metricInBoundaryCoordinates, spatialDirection,
      LinearMap.BilinForm.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rwa [hcoordinates] at hmatrix

theorem principal_uniformlyElliptic_on_compact (center : BoundaryPoint M)
    (data : SmoothInitialData M) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ (extChartAt (𝓡∂ 3) center.val).target) :
    ∃ constant > 0, Elliptic.IsUniformlyElliptic
      (coordinatePrincipal (metricInBoundaryCoordinates center data)) region constant := by
  have hmetric := (metricInBoundaryCoordinates_continuousOn center data).mono hregion
  have hinverse : ContinuousOn
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹) region := by
    intro point hpoint
    apply (continuousAt_matrix_inv (metricInBoundaryCoordinates center data point) ?_).comp_continuousWithinAt
      (hmetric point hpoint)
    simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀
      (metricInBoundaryCoordinates_posDef center data (hregion hpoint)).det_pos.ne'
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor →
      SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  exact Elliptic.exists_uniformlyElliptic_on_compact _ region hcompact hnonempty
    (hlinear.comp_continuousOn hinverse)
    (fun point hpoint => coordinatePrincipal_symmetric
      (metricInBoundaryCoordinates_posDef center data (hregion hpoint)))
    (fun point hpoint vector hvector => coordinatePrincipal_positive
      (metricInBoundaryCoordinates_posDef center data (hregion hpoint)) vector hvector)

end

end JSPPenrose.BoundaryPoint
