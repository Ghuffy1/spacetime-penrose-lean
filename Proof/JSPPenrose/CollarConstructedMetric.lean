import JSPPenrose.CollarJointProfiles
import JSPPenrose.ProductCollarNullForm

/-!
The actual smooth native collar metric built from the concrete profiles,
with zero future null form, prescribed initial leaf metric and tensor
components, and zero terminal tensor.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def constructedCollarMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal length scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hscale : 0 < scale) :
    ContMDiffRiemannianMetric ProductCollar.model ∞ (SurfacePoint × ℝ)
      (ProductCollar.Tangent : S × ℝ → Type _) :=
  ProductCollar.smoothMetric surface data (collarLapse first second scale)
    (collarFactor first second initial terminal length scale)
    (collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive)
    (collarFactor_joint_smooth first second initial terminal length scale hfirst hsecond hinitial
      hfirstPositive hsecondPositive)
    (fun pair => (collarLapse_positive first second scale hscale pair).ne')

theorem constructedCollar_tensor_smooth (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) :
    ContMDiff ProductCollar.model
      (ProductCollar.model.prod 𝓘(ℝ, (SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ)) ∞
      (fun pair => TotalSpace.mk' ((SurfacePoint × ℝ) →L[ℝ] (SurfacePoint × ℝ) →L[ℝ] ℝ) pair
        (ProductCollar.tensorForm surface data (collarLapse first second scale)
          (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
          (collarCorrection terminal height length regularizer) (collarDrift field) pair)) :=
  ProductCollar.tensorForm_smooth surface data
    (collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive)
    (collarFactor_joint_smooth first second initial terminal length scale hfirst hsecond hinitial
      hfirstPositive hsecondPositive)
    (collarCoefficient_joint_smooth initial terminal length hinitial)
    (collarCorrection_joint_smooth terminal height length regularizer hterminal hregularizer)
    (collarDrift_joint_smooth field hfield)

theorem constructedCollar_futureNullForm_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hscale : 0 < scale) (pair : S × ℝ) :
    ProductCollar.futureNullSecondFundamentalForm surface data
      (collarLapse first second scale) (collarFactor first second initial terminal length scale)
      (collarCoefficient initial terminal length) (collarCorrection terminal height length regularizer)
      (collarDrift field)
      (collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive)
      (collarFactor_joint_smooth first second initial terminal length scale hfirst hsecond hinitial
        hfirstPositive hsecondPositive)
      (fun other => (collarLapse_positive first second scale hscale other).ne') pair = 0 := by
  apply ProductCollar.futureNullSecondFundamentalForm_eq_zero
  exact (collarFactor_time_derivative first second initial terminal length scale hfirst hsecond hinitial
    hfirstPositive hsecondPositive pair.1 pair.2).deriv

theorem constructedCollar_metric_initial (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal length scale : ℝ) (point : S)
    (left right : SurfaceTangent point) :
    ProductCollar.metricForm surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (point, 0) (left, 0) (right, 0) =
      surface.inducedMetric data point left right := by
  rw [ProductCollar.metricForm_apply, collarFactor_initial]
  simp only [mul_zero, zero_add, Real.exp_zero, one_mul]

theorem constructedCollar_tensor_initial_tangent (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ) (point : S)
    (left right : SurfaceTangent point) :
    ProductCollar.tensorForm surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
      (collarCorrection terminal height length regularizer) (collarDrift field)
      (point, 0) (left, 0) (right, 0) =
      initial point * surface.inducedMetric data point left right := by
  rw [ProductCollar.tensorForm_apply, collarFactor_initial, collarCoefficient_initial]
  simp only [mul_zero, zero_mul, zero_add, Real.exp_zero, mul_one]

theorem constructedCollar_tensor_initial_mixed (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ) (hscale : 0 < scale) (point : S)
    (vector : SurfaceTangent point) :
    ProductCollar.tensorForm surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
      (collarCorrection terminal height length regularizer) (collarDrift field)
      (point, 0) (ProductCollar.normal (collarLapse first second scale) (point, 0)) (vector, 0) =
      surface.inducedMetric data point (field point) vector := by
  rw [ProductCollar.tensorForm_normal_tangent surface data _ _ _ _ _ _
    (collarLapse_positive first second scale hscale (point, 0)).ne', collarDrift_initial]

theorem constructedCollar_tensor_terminal_zero (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale time : ℝ) (point : S) (htime : 7 / 8 < time) :
    ProductCollar.tensorForm surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
      (collarCorrection terminal height length regularizer) (collarDrift field) (point, time) = 0 := by
  ext left right
  rw [ProductCollar.tensorForm_apply,
    collarCoefficient_terminal_zero initial terminal length point htime.le,
    collarCorrection_terminal_zero terminal height length regularizer point htime,
    collarDrift_terminal_zero field point (by linarith only [htime])]
  simp only [mul_zero, zero_mul, add_zero, map_zero, zero_apply]

theorem constructedCollar_metric_terminal_constant (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second initial : S → ℝ) (terminal length scale : ℝ)
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (point : S) {time : ℝ} (htime : 7 / 8 ≤ time)
    (left right : SurfaceTangent point × ℝ) :
    ProductCollar.metricForm surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (point, time) left right =
    ProductCollar.metricForm surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (point, 7 / 8) left right := by
  rw [ProductCollar.metricForm_apply, ProductCollar.metricForm_apply,
    collarLapse_terminal first second scale hsecondPositive point (by linarith only [htime]),
    collarLapse_terminal first second scale hsecondPositive point (by norm_num),
    collarFactor_constant_after_terminal first second initial terminal length scale
      hfirst hsecond hinitial hfirstPositive hsecondPositive point htime]

end

end JSPPenrose.EmbeddedSurface
