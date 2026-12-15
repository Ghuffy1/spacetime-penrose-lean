module

public import JSPPenrose.ConformalHessian

/-!
The conformal change of connection as a bilinear tensor. Its derivative is
expressed through the original connection, gradient and scalar Hessian.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def conformalConnectionTensor (data : SmoothInitialData M) (factor : M → ℝ) (point : M) :
    SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] SpatialTangent point :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let first := (mvfderiv (I := 𝓡∂ 3) factor point).smulRight
    (ContinuousLinearMap.id ℝ (SpatialTangent point))
  let last := ((ContinuousLinearMap.smulRightL ℝ (SpatialTangent point) (SpatialTangent point)).flip
    (data.gradient factor point)).comp (data.metric.inner point)
  (2 * (factor point)⁻¹) • (first + first.flip - last)

theorem conformalConnectionTensor_apply (data : SmoothInitialData M) (factor : M → ℝ) (point : M)
    (first second : SpatialTangent point) :
    data.conformalConnectionTensor factor point first second = (2 * (factor point)⁻¹) •
      (mvfderiv (I := 𝓡∂ 3) factor point first • second +
        mvfderiv (I := 𝓡∂ 3) factor point second • first -
        data.metric.inner point first second • data.gradient factor point) := by
  simp only [conformalConnectionTensor, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRightL_apply_apply]

theorem conformalConnectionTensor_symmetric (data : SmoothInitialData M) (factor : M → ℝ)
    (point : M) (first second : SpatialTangent point) :
    data.conformalConnectionTensor factor point first second =
      data.conformalConnectionTensor factor point second first := by
  rw [data.conformalConnectionTensor_apply, data.conformalConnectionTensor_apply,
    data.metric.symm point first second, add_comm]

theorem conformal_connection_eq_add_tensor (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {Y : SpatialVectorField M} {point : M}
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point) (direction : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).connection Y point direction =
      data.connection Y point direction + data.conformalConnectionTensor factor point direction (Y point) := by
  rw [data.conformalConnectionTensor_apply]
  exact data.conformal_connection_apply factor hsmooth hpositive hY direction

theorem conformalConnectionTensor_smooth (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {X Y : SpatialVectorField M} {point : M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (data.conformalConnectionTensor factor x (X x) (Y x))) point := by
  have hfactor := hsmooth.contMDiffAt (x := point)
  have hfirst := hfactor.mvfderiv hX (by simp)
  have hsecond := hfactor.mvfderiv hY (by simp)
  have hmetric := tensorEvaluation_smoothAt (data.metric.contMDiff.contMDiffAt (x := point)) hX hY
  have hgradient := data.gradient_smooth hfactor
  have hscalar : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun x => 2 * (factor x)⁻¹) point :=
    contMDiffAt_const.mul (hfactor.inv₀ (hpositive point).ne')
  simpa only [data.conformalConnectionTensor_apply, Pi.smul_apply', Pi.add_apply, Pi.sub_apply] using
    hscalar.smul_section (((hfirst.smul_section hY).add_section
      (hsecond.smul_section hX)).sub_section (hmetric.smul_section hgradient))

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem conformalCoefficient_derivative (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) (direction : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) (fun x => 2 * (factor x)⁻¹) point direction =
      -2 * (factor point ^ 2)⁻¹ * mvfderiv (I := 𝓡∂ 3) factor point direction := by
  have hfactor := hsmooth.mdifferentiableAt (x := point) (by simp)
  have hscalar : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => 2 * (factor x)⁻¹) point :=
    mdifferentiableAt_const.mul (hfactor.inv (hpositive point).ne')
  have hidentity : (fun x => factor x * (2 * (factor x)⁻¹)) = fun _ : M => (2 : ℝ) := by
    funext x
    field_simp [(hpositive x).ne']
  have hproduct := congrArg (fun derivative => derivative direction) (mvfderiv_fun_mul hfactor hscalar)
  rw [hidentity] at hproduct
  simp only [mvfderiv_const, zero_apply, add_apply, smul_apply, smul_eq_mul] at hproduct
  apply mul_left_cancel₀ (hpositive point).ne'
  calc
    _ = -(2 * (factor point)⁻¹) * mvfderiv (I := 𝓡∂ 3) factor point direction := by
      linear_combination -hproduct
    _ = _ := by field_simp [(hpositive point).ne']

end

end JSPPenrose.SmoothInitialData
