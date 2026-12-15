import JSPPenrose.CommonCollarSeamMetric
import JSPPenrose.OutwardCollarSeamDerivative
import JSPPenrose.FullMetricPrincipalPart

/-!
The full normal trace of the actual metric derivative jump is twice the
mean-curvature jump. The original mean is computed from the normal collar
and the constructed derivative is computed from its time rescaling.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix
open scoped BigOperators Topology

theorem partialDerivative_zero_eq_leaf_deriv (function : SpatialPoint → ℝ)
    (point : SurfacePoint) (hfunction : DifferentiableAt ℝ function (leafInclusion 0 point)) :
    partialDerivative 0 function (leafInclusion 0 point) =
      deriv (fun time => function (leafInclusion time point)) 0 := by
  have hpath : HasDerivAt (fun time : ℝ => leafInclusion time point) (spatialDirection 0) 0 := by
    simpa only [leafInclusion, one_smul] using!
      ((hasDerivAt_id (0 : ℝ)).smul_const (spatialDirection 0)).const_add
        (BoundaryModel.inclusion point)
  exact (hfunction.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath).deriv.symm

theorem gaussianNormalTrace_scalar_self (leaf : LeafMatrix) (hdet : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first) (scalar : ℝ) :
    gaussianNormalTrace leaf (scalar • leaf) = 2 * scalar := by
  have hprod := Matrix.nonsing_inv_mul leaf (isUnit_iff_ne_zero.mpr hdet)
  have hf (i : Fin 2) : ∑ j, leaf⁻¹ i j * (scalar • leaf) i j = scalar := by
    calc
      _ = scalar * (leaf⁻¹ * leaf) i i := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.smul_apply, smul_eq_mul, hsymmetric i j]
        ring
      _ = scalar := by rw [hprod, Matrix.one_apply_eq, mul_one]
  unfold gaussianNormalTrace
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem gaussianNormalTrace_sub (leaf first second : LeafMatrix) :
    gaussianNormalTrace leaf (first - second) =
      gaussianNormalTrace leaf first - gaussianNormalTrace leaf second := by
  simp only [gaussianNormalTrace, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

end

end JSPPenrose.CollarCoordinates

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

omit [T2Space M] in
theorem common_metric_normal_trace_jump
    {surface : EmbeddedSurface M S} {data : SmoothInitialData M}
    (normal : surface.UnitNormalField data)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (hzero : ∀ point, collar (0, point) = surface.map point)
    (hvelocity : ∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter => collar (parameter, point)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (normal.value point)))
    (lapse factor coefficient correction : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hcorrection : ContMDiff ProductCollar.model 𝓘(ℝ, ℝ) ∞ correction)
    (hfield : ContMDiff ProductCollar.model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    (hfactorZero : ∀ point, factor (point, 0) = 0)
    (evolution : S → ℝ)
    (hevolution : ∀ point, HasDerivAt (fun time => factor (point, time))
      (-lapse (point, 0) * evolution point) 0)
    (hleft : left < 0) (hright : 0 < right) (center : S) (coordinate : SurfacePoint)
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    let original := compactInitialData data collar hforward hbackward hcontained
    let attached := ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
      hlapse hfactor hcoefficient hcorrection hfield hpositive
    let chart := ProductCollar.interiorChart (left := left) (right := right) center
    let location := CollarCoordinates.leafInclusion 0 coordinate
    CollarCoordinates.fullNormalTrace (chart.metricInCoordinates original location)
      (fun row column => partialDerivative 0
        (fun other => chart.metricInCoordinates attached other row column -
          chart.metricInCoordinates original other row column) location) =
      2 * (2 * evolution ((chartAt SurfacePoint center).symm coordinate) -
        normal.meanCurvature ((chartAt SurfacePoint center).symm coordinate)) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  let original := compactInitialData data collar hforward hbackward hcontained
  let attached := ProductCollar.outwardCompactInitialData (left := left) (right := right) surface data lapse factor coefficient correction field
    hlapse hfactor hcoefficient hcorrection hfield hpositive
  let chart := ProductCollar.interiorChart (left := left) (right := right) center
  let location := CollarCoordinates.leafInclusion 0 coordinate
  let point := (chartAt SurfacePoint center).symm coordinate
  let leaf := surface.surfaceChartMetric data center coordinate
  let originalDerivative : CollarCoordinates.LeafMatrix := fun row column =>
    partialDerivative 0 (fun other => chart.metricInCoordinates original other row.succ column.succ) location
  have htarget : location ∈ chart.chart.target := by
    rw [ProductCollar.interiorChart_target]
    rw [mem_ofPred, CollarCoordinates.leafInclusion_zero]
    simpa only [location, CollarCoordinates.leafInclusion, zero_smul, add_zero, BoundaryModel.projection_inclusion] using
      And.intro hcoordinate (And.intro hleft hright)
  have hmetric := compact_metric_zero normal collar hforward hbackward hcontained hzero hvelocity
    hleft hright center coordinate hcoordinate
  have hfields : ∀ᶠ other in 𝓝 location,
      chart.metricInCoordinates attached other =
        ProductCollar.outwardCoordinateMetric surface data center lapse factor hlapse hpositive other := by
    filter_upwards [chart.chart.open_target.mem_nhds htarget] with other hother
    rw [ProductCollar.interiorChart_target] at hother
    exact (ProductCollar.outwardCompactInitialData_coordinates surface data lapse factor coefficient correction
      field hlapse hfactor hcoefficient hcorrection hfield hpositive center hother.1 hother.2.1 hother.2.2).1
  have hattachedDerivative (row column : Fin 2) :
      partialDerivative 0 (fun other => chart.metricInCoordinates attached other row.succ column.succ) location =
        2 * evolution point * leaf row column := by
    have hactual : DifferentiableAt ℝ
        (fun other => chart.metricInCoordinates attached other row.succ column.succ) location :=
      (chart.metricEntry_contDiffAt attached row.succ column.succ htarget).differentiableAt (by simp)
    rw [CollarCoordinates.partialDerivative_zero_eq_leaf_deriv _ coordinate hactual]
    have hcurve : (fun time => chart.metricInCoordinates attached
        (CollarCoordinates.leafInclusion time coordinate) row.succ column.succ) =ᶠ[𝓝 0]
        (fun time => ProductCollar.outwardCoordinateMetric surface data center lapse factor hlapse hpositive
          (CollarCoordinates.leafInclusion time coordinate) row.succ column.succ) := by
      have hcontinuous : Continuous (fun time : ℝ => CollarCoordinates.leafInclusion time coordinate) := by
        exact continuous_const.add (continuous_id.smul continuous_const)
      have hnear := (hcontinuous.continuousAt (x := 0)).eventually hfields
      exact hnear.mono (fun _ h => congrArg (fun tensor : CovariantTensor => tensor row.succ column.succ) h)
    rw [hcurve.deriv_eq]
    exact ProductCollar.outwardCoordinateMetric_normal_derivative surface data lapse factor
      (fun pair => evolution pair.1) hlapse hfactor hpositive hfactorZero hevolution
      center coordinate hcoordinate row column
  have hderivative (row column : Fin 2) :
      partialDerivative 0 (fun other => chart.metricInCoordinates attached other row.succ column.succ -
        chart.metricInCoordinates original other row.succ column.succ) location =
      ((2 * evolution point) • leaf - originalDerivative) row column := by
    unfold partialDerivative
    erw [fderiv_sub
      ((chart.metricEntry_contDiffAt attached row.succ column.succ htarget).differentiableAt (by simp))
      ((chart.metricEntry_contDiffAt original row.succ column.succ htarget).differentiableAt (by simp)),
      sub_apply]
    change partialDerivative 0 (fun other => chart.metricInCoordinates attached other row.succ column.succ) location -
      originalDerivative row column = _
    simp only [hattachedDerivative, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have hmean := compact_meanCurvature normal collar hforward hbackward hcontained hzero hvelocity
    hleft hright center point ((chartAt SurfacePoint center).map_target hcoordinate)
  rw [(chartAt SurfacePoint center).right_inv hcoordinate] at hmean
  have hmeanTrace : CollarCoordinates.gaussianNormalTrace leaf originalDerivative =
      2 * normal.meanCurvature point := by
    have hleaf : (fun row column : Fin 2 =>
        chart.metricInCoordinates original location row.succ column.succ) = leaf := by
      funext row column
      simpa only [CollarCoordinates.blockTensor_succ_succ] using
        congrArg (fun tensor : CovariantTensor => tensor row.succ column.succ) hmetric
    change normal.meanCurvature point =
      CollarCoordinates.gaussianNormalTrace
        (fun row column : Fin 2 => chart.metricInCoordinates original location row.succ column.succ)
        originalDerivative / 2 at hmean
    rw [hleaf] at hmean
    linarith
  change CollarCoordinates.fullNormalTrace (chart.metricInCoordinates original location) _ = _
  rw [hmetric, CollarCoordinates.fullNormalTrace_at_gaussian_seam leaf
    (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos.ne']
  have hmatrix : (fun row column : Fin 2 => partialDerivative 0
      (fun other => chart.metricInCoordinates attached other row.succ column.succ -
        chart.metricInCoordinates original other row.succ column.succ) location) =
      (((2 * evolution point) • leaf - originalDerivative) : CollarCoordinates.LeafMatrix) := by
    funext row column
    exact hderivative row column
  rw [hmatrix, CollarCoordinates.gaussianNormalTrace_sub,
    CollarCoordinates.gaussianNormalTrace_scalar_self leaf
      (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos.ne'
      (surface.surfaceChartMetric_symmetric data center coordinate), hmeanTrace]
  ring

end

end JSPPenrose.NormalCollarData
