module

public import JSPPenrose.LocalScalarComparison
public import JSPPenrose.NormalizedScalarEquation
public import JSPPenrose.ScalarCoreTailBoundOn

/-!
Local scalar germs determine intrinsic first and second derivatives.
The normalized zero extension therefore satisfies the scaled equation
and original-boundary Neumann datum wherever the truncation is a
neighborhood of the point under consideration.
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
theorem mvfderiv_eq_of_eventuallyEq {first second : M → ℝ} {point : M}
    (hequal : first =ᶠ[𝓝 point] second) :
    mvfderiv (I := 𝓡∂ 3) first point = mvfderiv (I := 𝓡∂ 3) second point := by
  ext vector
  change mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) first point vector =
    mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) second point vector
  have hderivative := hequal.mfderiv_eq (I := 𝓡∂ 3) (I' := 𝓘(ℝ, ℝ))
  exact congrArg (fun derivative => derivative vector) hderivative

namespace SmoothInitialData

theorem gradient_eq_of_eventuallyEq (data : SmoothInitialData M)
    {first second : M → ℝ} {point : M} (hequal : first =ᶠ[𝓝 point] second) :
    data.gradient first point = data.gradient second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_eq_of_eventuallyEq hequal]

theorem hessianTensor_eq_of_eventuallyEq (data : SmoothInitialData M)
    {first second : M → ℝ} {point : M}
    (hequal : first =ᶠ[𝓝 point] second)
    (hsecond : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 second point) :
    data.hessianTensor first point = data.hessianTensor second point := by
  have hfirst : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 first point :=
    hsecond.congr_of_eventuallyEq hequal
  have hgradient : ∀ᶠ other in 𝓝 point, data.gradient first other = data.gradient second other := by
    filter_upwards [hequal.eventuallyEq_nhds] with other hother
    exact data.gradient_eq_of_eventuallyEq hother
  have hconnection := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((data.gradient_contMDiffAt_one hfirst).mdifferentiableAt (by norm_num))
    ((data.gradient_contMDiffAt_one hsecond).mdifferentiableAt (by norm_num))
    (by simp) hgradient
  exact congrArg (fun derivative => (data.metric.inner point).comp derivative) hconnection

theorem laplacian_eq_of_eventuallyEq (data : SmoothInitialData M)
    {first second : M → ℝ} {point : M}
    (hequal : first =ᶠ[𝓝 point] second)
    (hsecond : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 second point) :
    data.laplacian first point = data.laplacian second point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change MetricContraction.trace (data.hessianTensor first point) =
    MetricContraction.trace (data.hessianTensor second point)
  exact congrArg MetricContraction.trace
    (data.hessianTensor_eq_of_eventuallyEq hequal hsecond)

theorem regularizedGradientNorm_eq_of_eventuallyEq (data : SmoothInitialData M)
    {first second : M → ℝ} {point : M} (regularizer : M → ℝ)
    (hequal : first =ᶠ[𝓝 point] second) :
    data.regularizedGradientNorm first regularizer point =
      data.regularizedGradientNorm second regularizer point := by
  simp only [regularizedGradientNorm, data.gradient_eq_of_eventuallyEq hequal]

theorem hessianTensor_affine_at (data : SmoothInitialData M) (function : M → ℝ)
    {point : M} (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (constant scalar : ℝ) (direction vector : SpatialTangent point) :
    data.hessianTensor (fun other => constant + scalar * function other) point direction vector =
      scalar * data.hessianTensor function point direction vector := by
  have hregularNear :=
    (contMDiffAt_iff_contMDiffAt_nhds (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mp hsmooth
  have hgradient : ∀ᶠ other in 𝓝 point,
      data.gradient (fun other => constant + scalar * function other) other =
        scalar • data.gradient function other := by
    filter_upwards [hregularNear] with other hother
    exact data.gradient_affine (hother.mdifferentiableAt (by norm_num)) constant scalar
  have hbase := data.gradient_contMDiffAt_one hsmooth
  have hscaled : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent 1
      (fun other => TotalSpace.mk' SpatialPoint other (scalar • data.gradient function other)) point :=
    contMDiffAt_const.smul_section hbase
  have haffine : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2
      (fun other => constant + scalar * function other) point :=
    contMDiffAt_const.add (contMDiffAt_const.mul hsmooth)
  have hconnection := data.connection.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((data.gradient_contMDiffAt_one haffine).mdifferentiableAt (by norm_num))
    (hscaled.mdifferentiableAt (by norm_num)) (by simp) hgradient
  have hlinear := data.connection.isCovariantDerivativeOnUniv.smul_const scalar
    (hbase.mdifferentiableAt (by norm_num))
  change data.connection (fun other => scalar • data.gradient function other) point =
    scalar • data.connection (data.gradient function) point at hlinear
  simp only [hessianTensor]
  change data.metric.inner point
      (data.connection (data.gradient (fun other => constant + scalar * function other)) point direction)
      vector = _
  rw [hconnection, hlinear]
  simp only [smul_apply, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]

theorem laplacian_affine_at (data : SmoothInitialData M) (function : M → ℝ)
    {point : M} (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (constant scalar : ℝ) :
    data.laplacian (fun other => constant + scalar * function other) point =
      scalar * data.laplacian function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum function point basis]
  simp_rw [data.hessianTensor_affine_at function hsmooth constant scalar]
  rw [Finset.mul_sum]

theorem scaled_regularized_equation_at (data : SmoothInitialData M)
    (function coefficient regularizer forcing : M → ℝ) {point : M}
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (scalar : ℝ) (hnonnegative : 0 ≤ scalar)
    (hequation : -data.laplacian function point = coefficient point *
      data.regularizedGradientNorm function regularizer point + forcing point) :
    -data.laplacian (fun other => scalar * function other) point = coefficient point *
      data.regularizedGradientNorm (fun other => scalar * function other)
        (fun other => scalar * regularizer other) point + scalar * forcing point := by
  have hlap : data.laplacian (fun other => scalar * function other) point =
      scalar * data.laplacian function point := by
    simpa only [zero_add] using data.laplacian_affine_at function hsmooth 0 scalar
  rw [hlap, data.regularizedGradientNorm_scale function regularizer scalar hnonnegative point
    (hsmooth.mdifferentiableAt (by norm_num))]
  nlinarith [hequation]

end SmoothInitialData

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem zeroExtendedNormalize_eventuallyEq (domain : Set M) (function : M → ℝ) (maximum : ℝ)
    {point : M} (hpoint : domain ∈ 𝓝 point) :
    zeroExtendedNormalize domain function maximum =ᶠ[𝓝 point]
      (fun other => maximum⁻¹ * function other) := by
  classical
  filter_upwards [hpoint] with other hother
  simp only [zeroExtendedNormalize, ite_eq_left hother, div_eq_mul_inv, mul_comm]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem zeroExtendedNormalize_contMDiffAt (domain : Set M) (function : M → ℝ) (maximum : ℝ)
    {point : M} (hpoint : domain ∈ 𝓝 point)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (zeroExtendedNormalize domain function maximum) point :=
  (contMDiffAt_const.mul hfunction).congr_of_eventuallyEq
    (zeroExtendedNormalize_eventuallyEq domain function maximum hpoint)

theorem zeroExtendedNormalize_regularized_equation (data : SmoothInitialData M)
    (domain : Set M) (function coefficient regularizer forcing : M → ℝ) (maximum : ℝ)
    {point : M} (hpoint : domain ∈ 𝓝 point) (hmaximum : 0 < maximum)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function point)
    (hequation : -data.laplacian function point = coefficient point *
      data.regularizedGradientNorm function regularizer point + forcing point) :
    -data.laplacian (zeroExtendedNormalize domain function maximum) point = coefficient point *
      data.regularizedGradientNorm (zeroExtendedNormalize domain function maximum)
        (fun other => maximum⁻¹ * regularizer other) point + maximum⁻¹ * forcing point := by
  have hequal := zeroExtendedNormalize_eventuallyEq domain function maximum hpoint
  have hscaled : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (fun other => maximum⁻¹ * function other) point :=
    contMDiffAt_const.mul hfunction
  rw [data.laplacian_eq_of_eventuallyEq hequal hscaled,
    data.regularizedGradientNorm_eq_of_eventuallyEq _ hequal]
  exact data.scaled_regularized_equation_at function coefficient regularizer forcing hfunction
    maximum⁻¹ (inv_nonneg.mpr hmaximum.le) hequation

theorem zeroExtendedNormalize_neumann (data : SmoothInitialData M)
    (domain : Set M) (function : M → ℝ) (maximum : ℝ) (point : BoundaryPoint M)
    (hpoint : domain ∈ 𝓝 point.val)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) :
    mvfderiv (I := 𝓡∂ 3) (zeroExtendedNormalize domain function maximum) point.val
      (data.boundaryUnitNormal.value point) = -maximum⁻¹ := by
  rw [mvfderiv_eq_of_eventuallyEq (zeroExtendedNormalize_eventuallyEq domain function maximum hpoint)]
  exact data.scaled_neumann_derivative function maximum⁻¹ point hfunction hneumann

theorem zeroExtendedNormalize_regularized_equation_on (data : SmoothInitialData M)
    (domain : Set M) (function coefficient regularizer forcing : M → ℝ) (maximum : ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function domain)
    (hmaximum : 0 < maximum) {point : M} (hpoint : point ∈ interior domain)
    (hequation : -data.laplacian function point = coefficient point *
      data.regularizedGradientNorm function regularizer point + forcing point) :
    -data.laplacian (zeroExtendedNormalize domain function maximum) point = coefficient point *
      data.regularizedGradientNorm (zeroExtendedNormalize domain function maximum)
        (fun other => maximum⁻¹ * regularizer other) point + maximum⁻¹ * forcing point := by
  have hneighborhood : domain ∈ 𝓝 point := mem_interior_iff_mem_nhds.mp hpoint
  exact zeroExtendedNormalize_regularized_equation data domain function coefficient regularizer forcing
    maximum hneighborhood hmaximum (hfunction.contMDiffAt hneighborhood) hequation

theorem zeroExtendedNormalize_neumann_on (data : SmoothInitialData M)
    (domain : Set M) (function : M → ℝ) (maximum : ℝ)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function domain)
    (point : BoundaryPoint M) (hpoint : point.val ∈ interior domain)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = -1) :
    mvfderiv (I := 𝓡∂ 3) (zeroExtendedNormalize domain function maximum) point.val
      (data.boundaryUnitNormal.value point) = -maximum⁻¹ := by
  have hneighborhood : domain ∈ 𝓝 point.val := mem_interior_iff_mem_nhds.mp hpoint
  exact zeroExtendedNormalize_neumann data domain function maximum point hneighborhood
    ((hfunction.contMDiffAt hneighborhood).mdifferentiableAt (by norm_num)) hneumann

theorem zeroExtendedNormalize_eventual_equation (data : SmoothInitialData M)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ) (maximum : ℕ → ℝ)
    (coefficient regularizer forcing : M → ℝ)
    (hsmooth : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hmaximum : ∀ index, 0 < maximum index)
    (hcover : ∀ point, ∀ᶠ index in atTop, point ∈ interior (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point = coefficient point *
        data.regularizedGradientNorm (sequence index) regularizer point + forcing point) :
    ∀ point ∈ (𝓡∂ 3).interior M, ∀ᶠ index in atTop,
      -data.laplacian (zeroExtendedNormalize (domain index) (sequence index) (maximum index)) point =
        coefficient point * data.regularizedGradientNorm
          (zeroExtendedNormalize (domain index) (sequence index) (maximum index))
          (fun other => (maximum index)⁻¹ * regularizer other) point +
            (maximum index)⁻¹ * forcing point := by
  intro point hinterior
  filter_upwards [hcover point] with index hpoint
  exact zeroExtendedNormalize_regularized_equation_on data (domain index) (sequence index)
    coefficient regularizer forcing (maximum index) (hsmooth index) (hmaximum index) hpoint
    (hequation index point hpoint hinterior)

theorem zeroExtendedNormalize_eventual_neumann (data : SmoothInitialData M)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ) (maximum : ℕ → ℝ)
    (hsmooth : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hcover : ∀ point, ∀ᶠ index in atTop, point ∈ interior (domain index))
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1) :
    ∀ point : BoundaryPoint M, ∀ᶠ index in atTop,
      mvfderiv (I := 𝓡∂ 3) (zeroExtendedNormalize (domain index) (sequence index) (maximum index))
        point.val (data.boundaryUnitNormal.value point) = -(maximum index)⁻¹ := by
  intro point
  filter_upwards [hcover point.val] with index hpoint
  exact zeroExtendedNormalize_neumann_on data (domain index) (sequence index) (maximum index)
    (hsmooth index) point hpoint (hneumann index point hpoint)

end

end JSPPenrose
