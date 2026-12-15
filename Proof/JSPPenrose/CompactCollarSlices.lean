import JSPPenrose.CompactCollarNormal
import JSPPenrose.InteriorSmoothEmbedding
import JSPPenrose.SurfaceNormalField

/-!
Every strictly interior time slice of the compact collar is an actual
smooth embedded surface. The reciprocal-lapse normal is its unit normal
and points in increasing time when the lapse is positive.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [Fact (left < right)]

local instance compactCollarSlicesInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarSlicesInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

theorem compactSlice_differential_injective (time : Set.Icc left right) (point : S) :
    Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point) := by
  intro first second hequality
  have h := congrArg (mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)) hequality
  rw [compactSlice_differential, compactSlice_differential,
    inclusion_compactLeafVector, inclusion_compactLeafVector] at h
  exact congrArg Prod.fst h

attribute [local instance] compactRechartProductChartedSpace compactRechartProductIsManifold

omit [IsManifold (𝓡 2) ∞ S] in
theorem compactSlice_interior (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S) :
    (𝓡∂ 3).IsInteriorPoint (compactSlice time point) := by
  have hinterior : intervalProductModel.IsInteriorPoint (point, time) := by
    change (point, time) ∈ intervalProductModel.interior (S × Set.Icc left right)
    rw [intervalProductModel, ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior ⟨hleft, hright⟩⟩
  exact ((compactHalfSpaceDiffeomorph.isLocalDiffeomorph (point, time)).isInteriorPoint_iff
    (by simp)).mp hinterior

def interiorSliceSurface (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) :
    EmbeddedSurface (S × Set.Icc left right) S where
  map := compactSlice time
  smoothEmbedding := isSmoothEmbedding_of_interior (compactSlice time) (compactSlice_smooth time)
    (isEmbedding_prodMkLeft time) (compactSlice_differential_injective time)
    (compactSlice_interior time hleft hright)

variable [CompactSpace S]
  (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

def interiorSliceNormal (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) :
    (interiorSliceSurface time hleft hright).UnitNormalField
      (compactInitialData surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) :=
  EmbeddedSurface.UnitNormalField.ofAmbient (interiorSliceSurface time hleft hright)
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive)
    (compactNormal lapse) ⟨compactNormal_smooth lapse hlapse hpositive, fun point =>
      ⟨compactNormal_metric_unit surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time),
        fun vector => compactNormal_metric_slice surface data lapse factor coefficient normalCorrection field
          hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time point vector⟩⟩

theorem interiorSlice_inducedMetric (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S)
    (first second : SurfaceTangent point) :
    (interiorSliceSurface time hleft hright).inducedMetric
      (compactInitialData surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) point first second =
      Real.exp (2 * factor (point, time.val)) * surface.inducedMetric data point first second := by
  change (compactInitialData surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).metric.inner (point, time)
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point first)
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point second) = _
  rw [compactSlice_differential, compactSlice_differential, compactInitialData_metric_apply,
    inclusion_compactLeafVector, inclusion_compactLeafVector, metricForm_apply]
  simp only [rechartedInclusion_apply, mul_zero, zero_add]

theorem interiorSlice_inducedTensor (time : Set.Icc left right)
    (hleft : left < time.val) (hright : time.val < right) (point : S)
    (first second : SurfaceTangent point) :
    (interiorSliceSurface time hleft hright).inducedTensor
      (compactInitialData surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) point first second =
      coefficient (point, time.val) *
        (Real.exp (2 * factor (point, time.val)) * surface.inducedMetric data point first second) := by
  change tensorForm surface data lapse factor coefficient normalCorrection field (rechartedInclusion (point, time))
    (mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point first))
    (mfderiv (𝓡∂ 3) model rechartedInclusion (point, time)
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point second)) = _
  rw [compactSlice_differential, compactSlice_differential,
    inclusion_compactLeafVector, inclusion_compactLeafVector, tensorForm_tangent, metricForm_apply]
  simp only [rechartedInclusion_apply, mul_zero, zero_add]

end

end JSPPenrose.ProductCollar
