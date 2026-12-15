module

public import JSPPenrose.ConformalCurvature

/-!
Scalar contractions of the conformal curvature formula. The sectional
identity is taken in an orthonormal pair for the original metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformalConnectionTensor_pairing (data : SmoothInitialData M) (factor : M → ℝ)
    (point : M) (observer first second : SpatialTangent point) :
    data.metric.inner point observer (data.conformalConnectionTensor factor point first second) =
      (2 * (factor point)⁻¹) *
        (mvfderiv (I := 𝓡∂ 3) factor point first * data.metric.inner point observer second +
          mvfderiv (I := 𝓡∂ 3) factor point second * data.metric.inner point observer first -
          data.metric.inner point first second * mvfderiv (I := 𝓡∂ 3) factor point observer) := by
  rw [data.conformalConnectionTensor_apply]
  simp only [map_smul, map_add, map_sub, smul_eq_mul]
  rw [data.metric.symm point observer (data.gradient factor point), data.gradient_pairing]

theorem differential_conformalConnectionTensor (data : SmoothInitialData M) (factor : M → ℝ)
    (point : M) (first second : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) factor point (data.conformalConnectionTensor factor point first second) =
      (2 * (factor point)⁻¹) *
        (2 * mvfderiv (I := 𝓡∂ 3) factor point first * mvfderiv (I := 𝓡∂ 3) factor point second -
          data.metric.inner point first second *
            mvfderiv (I := 𝓡∂ 3) factor point (data.gradient factor point)) := by
  rw [data.conformalConnectionTensor_apply]
  simp only [map_smul, map_add, map_sub, smul_eq_mul]
  ring

theorem conformalConnectionDerivative_pairing (data : SmoothInitialData M) (factor : M → ℝ)
    (point : M) (observer direction first second : SpatialTangent point) :
    data.metric.inner point observer
        (data.conformalConnectionDerivative factor point direction first second) =
      (-2 * (factor point ^ 2)⁻¹ * mvfderiv (I := 𝓡∂ 3) factor point direction) *
          (mvfderiv (I := 𝓡∂ 3) factor point first * data.metric.inner point observer second +
            mvfderiv (I := 𝓡∂ 3) factor point second * data.metric.inner point observer first -
            data.metric.inner point first second * mvfderiv (I := 𝓡∂ 3) factor point observer) +
        (2 * (factor point)⁻¹) *
          (data.hessianTensor factor point direction first * data.metric.inner point observer second +
            data.hessianTensor factor point direction second * data.metric.inner point observer first -
            data.metric.inner point first second * data.hessianTensor factor point direction observer) := by
  simp only [conformalConnectionDerivative, map_add, map_sub, map_smul, smul_eq_mul]
  rw [data.metric.symm point observer (data.gradient factor point), data.gradient_pairing,
    data.metric.symm point observer (data.connection (data.gradient factor) point direction),
    ← data.hessianTensor_apply]

theorem conformal_riemannTensor_sectional (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (first second : SpatialTangent point)
    (hfirst : data.metric.inner point first first = 1)
    (hsecond : data.metric.inner point second second = 1)
    (horthogonal : data.metric.inner point first second = 0) :
    data.metric.inner point first
        ((data.conformal factor hsmooth hpositive).riemannTensor point first second second) =
      data.metric.inner point first (data.riemannTensor point first second second) +
        (6 * (factor point ^ 2)⁻¹) *
          (mvfderiv (I := 𝓡∂ 3) factor point first ^ 2 +
            mvfderiv (I := 𝓡∂ 3) factor point second ^ 2) -
        (2 * (factor point)⁻¹) *
          (data.hessianTensor factor point first first + data.hessianTensor factor point second second) -
        (4 * (factor point ^ 2)⁻¹) *
          mvfderiv (I := 𝓡∂ 3) factor point (data.gradient factor point) := by
  have hreverse : data.metric.inner point second first = 0 := by
    rw [data.metric.symm, horthogonal]
  rw [data.conformal_riemannTensor factor hsmooth hpositive]
  simp only [map_add, map_sub]
  simp_rw [data.conformalConnectionDerivative_pairing, data.conformalConnectionTensor_pairing,
    data.differential_conformalConnectionTensor]
  simp only [hfirst, hsecond, horthogonal, hreverse, mul_zero, mul_one, zero_mul,
    add_zero, zero_add, sub_zero]
  field_simp [(hpositive point).ne']
  ring

end

end JSPPenrose.SmoothInitialData
