module

public import JSPPenrose.ProductCollarShape

/-!
The actual future null second fundamental form of each native collar
leaf vanishes under the prescribed scalar evolution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def leafTensor (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ) :
    SurfaceTangent point.1 →L[ℝ] SurfaceTangent point.1 →L[ℝ] ℝ :=
  (tensorForm surface data lapse factor coefficient normalCorrection field point).bilinearComp
    (ContinuousLinearMap.inl ℝ (SurfaceTangent point.1) ℝ)
    (ContinuousLinearMap.inl ℝ (SurfaceTangent point.1) ℝ)

theorem leafTensor_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1) (point : S × ℝ)
    (first second : SurfaceTangent point.1) :
    leafTensor surface data lapse factor coefficient normalCorrection field point first second =
      coefficient point * metricForm surface data lapse factor point (first, 0) (second, 0) := by
  exact tensorForm_tangent surface data lapse factor coefficient normalCorrection field point first second

def futureNullSecondFundamentalForm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S × ℝ) :
    SurfaceTangent point.1 →L[ℝ] SurfaceTangent point.1 →L[ℝ] ℝ :=
  leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point +
    leafTensor surface data lapse factor coefficient normalCorrection field point

theorem futureNullSecondFundamentalForm_eq_zero (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
    (field : (point : S × ℝ) → SurfaceTangent point.1)
    (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
    (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, lapse point ≠ 0) (point : S × ℝ)
    (hevolution : deriv (fun time => factor (point.1, time)) point.2 =
      -(lapse point * coefficient point)) :
    futureNullSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hpositive point = 0 := by
  ext first second
  change leafSecondFundamentalForm surface data lapse factor hlapse hfactor hpositive point first second +
    leafTensor surface data lapse factor coefficient normalCorrection field point first second = 0
  rw [leafSecondFundamentalForm_of_evolution surface data lapse factor coefficient
      hlapse hfactor hpositive point hevolution,
    leafTensor_apply]
  ring

end

end JSPPenrose.ProductCollar
