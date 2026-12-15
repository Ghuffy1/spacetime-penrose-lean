module

public import JSPPenrose.ScalarMinimum
public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
At an interior local minimum, the intrinsic Hessian is nonnegative on
each tangent direction. Local integral curves identify its directional
value with a second scalar derivative at the critical point.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem hasDerivAt_scalar_comp_curve {function : M → ℝ} {curve : ℝ → M} {time : ℝ}
    {vector : SpatialTangent (curve time)}
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (curve time))
    (hcurve : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve time ((1 : ℝ →L[ℝ] ℝ).smulRight vector)) :
    HasDerivAt (function ∘ curve) (mvfderiv (I := 𝓡∂ 3) function (curve time) vector) time := by
  have hcomposition := hfunction.comp time hcurve.mdifferentiableAt
  have hchain := mvfderiv_comp time hfunction hcurve.mdifferentiableAt
  rw [mvfderiv_eq_fderiv] at hchain
  have hvalue := congrArg (fun derivative : ℝ →L[ℝ] ℝ => derivative 1) hchain
  change fderiv ℝ (function ∘ curve) time 1 =
    mvfderiv (I := 𝓡∂ 3) function (curve time)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) curve time 1) at hvalue
  have h := (mdifferentiableAt_iff_differentiableAt.mp hcomposition).hasFDerivAt.hasDerivAt
  rw [hvalue, hcurve.mfderiv] at h
  change HasDerivAt (function ∘ curve)
    (mvfderiv (I := 𝓡∂ 3) function (curve time) ((1 : ℝ) • vector)) time at h
  simpa only [one_smul] using h

namespace SmoothInitialData

theorem hessian_nonneg_at_interior_minimum (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : M} (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hminimum : IsLocalMin function point) (vector : SpatialTangent point) :
    0 ≤ data.hessianTensor function point vector vector := by
  let field : SpatialVectorField M := extend SpatialPoint vector
  let directional : M → ℝ := fun other => mvfderiv (I := 𝓡∂ 3) function other (field other)
  have hfield : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (field other)) point :=
    contMDiffAt_extend (𝓡∂ 3) SpatialPoint vector
  obtain ⟨curve, hcurveZero, hcurve⟩ := exists_isMIntegralCurveAt_of_contMDiffAt
    (I := 𝓡∂ 3) (v := field) (0 : ℝ) (hfield.of_le (by simp)) hinterior
  have hfirstDerivative : deriv (function ∘ curve) =ᶠ[𝓝 (0 : ℝ)] directional ∘ curve := by
    filter_upwards [hcurve] with time htime
    exact (hasDerivAt_scalar_comp_curve (hfunction.mdifferentiableAt (by simp)) htime).deriv
  have hdirectional : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ directional point :=
    hfunction.contMDiffAt.mvfderiv hfield (by simp)
  have hsecond := hasDerivAt_scalar_comp_curve
    (show MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) directional (curve 0) by
      rw [hcurveZero]
      exact hdirectional.mdifferentiableAt (by simp)) hcurve.hasMFDerivAt
  have hsecondValue : deriv (deriv (function ∘ curve)) 0 =
      mvfderiv (I := 𝓡∂ 3) directional point vector := by
    rw [hfirstDerivative.deriv_eq]
    have h := hsecond.deriv
    rw [hcurveZero] at h
    simpa only [field, extend_apply_self] using h
  have hminimumCurve : IsLocalMin (function ∘ curve) 0 := by
    have h := hminimum
    rw [← hcurveZero] at h
    exact h.comp_continuous hcurve.continuousAt
  have hsecondNonnegative := deriv_deriv_nonneg_of_local_minimum hminimumCurve
    (hfunction.continuous.continuousAt.comp hcurve.continuousAt)
  have hcritical := mvfderiv_eq_zero_at_interior_minimum function
    (hfunction.mdifferentiableAt (by simp)) hinterior hminimum
  rw [data.hessianTensor_apply_eq_extend hfunction.contMDiffAt,
    hcritical, zero_apply, sub_zero]
  exact hsecondValue ▸ hsecondNonnegative

theorem laplacian_nonneg_at_interior_minimum (data : SmoothInitialData M)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    {point : M} (hinterior : (𝓡∂ 3).IsInteriorPoint point) (hminimum : IsLocalMin function point) :
    0 ≤ data.laplacian function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum function point basis]
  exact Finset.sum_nonneg fun index _ =>
    data.hessian_nonneg_at_interior_minimum function hfunction hinterior hminimum (basis index)

end SmoothInitialData

end

end JSPPenrose
