module

public import JSPPenrose.CompactProductRechart
public import JSPPenrose.SmoothMetricPullback
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
Actual smooth initial data on the compact collar S times a closed interval,
with the campaign's three-dimensional half-space model.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

local instance compactInitialProductChartedSpace {left right : ℝ} [Fact (left < right)] :
    ChartedSpace (SurfacePoint × EuclideanHalfSpace 1) (S × Set.Icc left right) :=
  @prodChartedSpace SurfacePoint _ S _ _ (EuclideanHalfSpace 1) _ (Set.Icc left right) _
    (instIccChartedSpace left right)

local instance compactInitialProductIsManifold {left right : ℝ} [Fact (left < right)] :
    IsManifold intervalProductModel ∞ (S × Set.Icc left right) :=
  IsManifold.prod S (Set.Icc left right)

def rechartedInclusion {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    (S × Set.Icc left right) → S × ℝ := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  exact intervalInclusion ∘ compactHalfSpaceDiffeomorph.symm

theorem rechartedInclusion_apply {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    rechartedInclusion point = (point.1, point.2.val) := rfl

theorem rechartedInclusion_smooth {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    ContMDiff (𝓡∂ 3) model ∞ (rechartedInclusion (S := S) (left := left) (right := right)) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  exact intervalInclusion_smooth.comp compactHalfSpaceDiffeomorph.symm.contMDiff

theorem rechartedInclusion_differential_injective {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    Function.Injective (mfderiv (𝓡∂ 3) model rechartedInclusion point) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  change Function.Injective (mfderiv (𝓡∂ 3) model
    (intervalInclusion ∘ compactHalfSpaceDiffeomorph.symm) point)
  rw [mfderiv_comp point
    (intervalInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp))
    (compactHalfSpaceDiffeomorph.symm.contMDiffAt.mdifferentiableAt (by simp))]
  exact (intervalInclusion_differential_injective (compactHalfSpaceDiffeomorph.symm point)).comp
    (compactHalfSpaceDiffeomorph.symm.isInvertible_mfderiv (by simp)).injective

def compactInitialData (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    [CompactSpace S] {left right : ℝ} [Fact (left < right)] :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    SmoothInitialData (S × Set.Icc left right) := by
  letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
  letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
  exact {
    metric := SmoothMetricPullback.metric
      (smoothMetric surface data lapse factor hlapse hfactor hpositive)
      rechartedInclusion rechartedInclusion_smooth rechartedInclusion_differential_injective
    secondFundamentalForm := SmoothMetricPullback.tensor
      (tensorForm surface data lapse factor coefficient normalCorrection field) rechartedInclusion
    tensor_symmetric := fun point first second =>
      tensorForm_symmetric surface data lapse factor coefficient normalCorrection field
        (rechartedInclusion point)
        (mfderiv (𝓡∂ 3) model rechartedInclusion point first)
        (mfderiv (𝓡∂ 3) model rechartedInclusion point second)
    tensor_smooth := SmoothMetricPullback.tensor_smooth
      (tensorForm surface data lapse factor coefficient normalCorrection field)
      (tensorForm_smooth surface data hlapse hfactor hcoefficient hnormalCorrection hfield)
      rechartedInclusion rechartedInclusion_smooth
    compact_boundary := compactHalfSpace_boundary_compact
  }

theorem compactInitialData_metric_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
    (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
    (hfield : ContMDiff model (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
    (hpositive : ∀ point, lapse point ≠ 0)
    [CompactSpace S] {left right : ℝ} [Fact (left < right)]
    (point : S × Set.Icc left right) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
    letI : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold
    ∀ first second : SpatialTangent point,
      (compactInitialData surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive).metric.inner point first second =
        metricForm surface data lapse factor (rechartedInclusion point)
          (mfderiv (𝓡∂ 3) model rechartedInclusion point first)
          (mfderiv (𝓡∂ 3) model rechartedInclusion point second) := by
  intro first second
  rfl

end

end JSPPenrose.ProductCollar
