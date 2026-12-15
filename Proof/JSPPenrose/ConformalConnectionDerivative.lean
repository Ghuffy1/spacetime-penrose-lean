module

public import JSPPenrose.ConformalConnectionTensor

/-!
The covariant derivative of the conformal connection difference. The
derivative is calculated using the scalar Hessian and metric compatibility.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def conformalConnectionDerivative (data : SmoothInitialData M) (factor : M → ℝ) (point : M)
    (direction first second : SpatialTangent point) : SpatialTangent point :=
  (-2 * (factor point ^ 2)⁻¹ * mvfderiv (I := 𝓡∂ 3) factor point direction) •
      (mvfderiv (I := 𝓡∂ 3) factor point first • second +
        mvfderiv (I := 𝓡∂ 3) factor point second • first -
        data.metric.inner point first second • data.gradient factor point) +
    (2 * (factor point)⁻¹) •
      (data.hessianTensor factor point direction first • second +
        data.hessianTensor factor point direction second • first -
        data.metric.inner point first second • data.connection (data.gradient factor) point direction)

theorem connection_conformalConnectionTensor (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {X Y : SpatialVectorField M} {point : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point)
    (direction : SpatialTangent point) :
    data.connection (fun x => data.conformalConnectionTensor factor x (X x) (Y x)) point direction =
      data.conformalConnectionTensor factor point (data.connection X point direction) (Y point) +
        data.conformalConnectionTensor factor point (X point) (data.connection Y point direction) +
        data.conformalConnectionDerivative factor point direction (X point) (Y point) := by
  let firstScalar := fun x => mvfderiv (I := 𝓡∂ 3) factor x (X x)
  let secondScalar := fun x => mvfderiv (I := 𝓡∂ 3) factor x (Y x)
  let metricScalar := fun x => data.metric.inner x (X x) (Y x)
  let scalar := fun x => 2 * (factor x)⁻¹
  let field := firstScalar • Y + secondScalar • X - metricScalar • data.gradient factor
  have hfactor := hsmooth.contMDiffAt (x := point)
  have hfirst : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ firstScalar point :=
    hfactor.mvfderiv hX (by simp)
  have hsecond : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ secondScalar point :=
    hfactor.mvfderiv hY (by simp)
  have hmetric : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ metricScalar point :=
    tensorEvaluation_smoothAt (data.metric.contMDiff.contMDiffAt (x := point)) hX hY
  have hgradient := data.gradient_smooth hfactor
  have hscalar : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar point :=
    contMDiffAt_const.mul (hfactor.inv₀ (hpositive point).ne')
  have hfirstField := hfirst.smul_section hY
  have hsecondField := hsecond.smul_section hX
  have hthirdField := hmetric.smul_section hgradient
  have hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (field x)) point :=
    (hfirstField.add_section hsecondField).sub_section hthirdField
  have hrepresentation :
      (fun x => data.conformalConnectionTensor factor x (X x) (Y x)) = scalar • field := by
    funext x
    exact data.conformalConnectionTensor_apply factor x (X x) (Y x)
  have hfirstDerivative : mvfderiv (I := 𝓡∂ 3) firstScalar point direction =
      data.hessianTensor factor point direction (X point) +
        mvfderiv (I := 𝓡∂ 3) factor point (data.connection X point direction) := by
    have h := data.hessianTensor_apply_of_field hfactor (hX.mdifferentiableAt (by simp)) direction
    change data.hessianTensor factor point direction (X point) =
      mvfderiv (I := 𝓡∂ 3) firstScalar point direction -
        mvfderiv (I := 𝓡∂ 3) factor point (data.connection X point direction) at h
    linarith
  have hsecondDerivative : mvfderiv (I := 𝓡∂ 3) secondScalar point direction =
      data.hessianTensor factor point direction (Y point) +
        mvfderiv (I := 𝓡∂ 3) factor point (data.connection Y point direction) := by
    have h := data.hessianTensor_apply_of_field hfactor (hY.mdifferentiableAt (by simp)) direction
    change data.hessianTensor factor point direction (Y point) =
      mvfderiv (I := 𝓡∂ 3) secondScalar point direction -
        mvfderiv (I := 𝓡∂ 3) factor point (data.connection Y point direction) at h
    linarith
  have hmetricDerivative : mvfderiv (I := 𝓡∂ 3) metricScalar point direction =
      data.metric.inner point (data.connection X point direction) (Y point) +
        data.metric.inner point (X point) (data.connection Y point direction) := by
    have h := data.connection_metricDerivative_zero direction
      (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    change mvfderiv (I := 𝓡∂ 3) metricScalar point direction -
      data.metric.inner point (data.connection X point direction) (Y point) -
        data.metric.inner point (X point) (data.connection Y point direction) = 0 at h
    linarith
  rw [hrepresentation,
    data.connection.isCovariantDerivativeOnUniv.leibniz
      (hfield.mdifferentiableAt (by simp)) (hscalar.mdifferentiableAt (by simp))]
  dsimp only [field]
  rw [data.connection_sub
      ((hfirstField.add_section hsecondField).mdifferentiableAt (by simp))
      (hthirdField.mdifferentiableAt (by simp)),
    data.connection.isCovariantDerivativeOnUniv.add
      (hfirstField.mdifferentiableAt (by simp)) (hsecondField.mdifferentiableAt (by simp)),
    data.connection.isCovariantDerivativeOnUniv.leibniz
      (hY.mdifferentiableAt (by simp)) (hfirst.mdifferentiableAt (by simp)),
    data.connection.isCovariantDerivativeOnUniv.leibniz
      (hX.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp)),
    data.connection.isCovariantDerivativeOnUniv.leibniz
      (hgradient.mdifferentiableAt (by simp)) (hmetric.mdifferentiableAt (by simp))]
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hfirstDerivative, hsecondDerivative, hmetricDerivative]
  simp only [scalar, conformalCoefficient_derivative factor hsmooth hpositive,
    conformalConnectionDerivative, data.conformalConnectionTensor_apply,
    firstScalar, secondScalar, metricScalar, Pi.add_apply, Pi.sub_apply, Pi.smul_apply']
  module

end

end JSPPenrose.SmoothInitialData
