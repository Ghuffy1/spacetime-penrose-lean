import JSPPenrose.CompactCollarSlices

/-!
The endpoint slices are actual smooth embedded boundary surfaces of the
compact recharted collar. Their preferred half-space charts place the
constant time coordinate on the boundary plane.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance compactCollarBoundarySlicesInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarBoundarySlicesInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

theorem interval_endpoint_chart_zero (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) :
    ((chartAt (EuclideanHalfSpace 1) time) time).val 0 = 0 := by
  rcases htime with hleft | hright
  · have hlt : time.val < right := hleft.symm ▸ hinterval.out
    rw [Icc_chartedSpaceChartAt_of_le_top hlt]
    change time.val - left = 0
    exact sub_eq_zero.mpr hleft
  · rw [Icc_chartedSpaceChartAt_of_top_le hright.ge]
    change right - time.val = 0
    exact sub_eq_zero.mpr hright.symm

theorem compactEndpointSlice_isSmoothEmbedding (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (compactSlice (S := S) time) := by
  have himmersion : IsImmersionOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ (compactSlice (S := S) time) := by
    intro point
    apply IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
      (compactSlice_smooth time).continuous.continuousAt BoundaryModel.split
    intro coordinate hcoordinate
    have htarget : coordinate ∈ (chartAt SurfacePoint point).target := by
      simpa only [EmbeddedSurface.surfaceChart_target_eq] using hcoordinate
    change BoundaryModel.split
      ((chartAt SurfacePoint point) ((chartAt SurfacePoint point).symm coordinate),
        ((chartAt (EuclideanHalfSpace 1) time) time).val 0) = BoundaryModel.split (coordinate, 0)
    rw [(chartAt SurfacePoint point).right_inv htarget, interval_endpoint_chart_zero time htime]
  exact ⟨himmersion.isImmersion, isEmbedding_prodMkLeft time⟩

def boundarySliceSurface (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) : EmbeddedSurface (S × Set.Icc left right) S where
  map := compactSlice time
  smoothEmbedding := compactEndpointSlice_isSmoothEmbedding time htime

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

def boundarySliceNormal (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) :
    (boundarySliceSurface time htime).UnitNormalField
      (compactInitialData surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive) :=
  EmbeddedSurface.UnitNormalField.ofAmbient (boundarySliceSurface time htime)
    (compactInitialData surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive)
    (compactNormal lapse) ⟨compactNormal_smooth lapse hlapse hpositive, fun point =>
      ⟨compactNormal_metric_unit surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time),
        fun vector => compactNormal_metric_slice surface data lapse factor coefficient normalCorrection field
          hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time point vector⟩⟩

theorem boundarySlice_inducedMetric (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) (point : S) (first second : SurfaceTangent point) :
    (boundarySliceSurface time htime).inducedMetric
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

end

end JSPPenrose.ProductCollar
