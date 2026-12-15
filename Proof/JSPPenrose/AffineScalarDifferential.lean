module

public import JSPPenrose.ConformalEnergyLimit

/-!
Affine scalar changes act linearly on the metric gradient, Hessian and
Laplacian. These identities are used for the family 1 + s * phi.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem affine_mvfderiv {function : M → ℝ} {point : M}
    (hdiff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) (constant scalar : ℝ) :
    mvfderiv (I := 𝓡∂ 3) (fun x => constant + scalar * function x) point =
      scalar • mvfderiv (I := 𝓡∂ 3) function point := by
  have hmul : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun x => scalar * function x) point :=
    mdifferentiableAt_const.mul hdiff
  rw [mvfderiv_fun_add (g := fun _ => constant) (g' := fun x => scalar * function x)
      mdifferentiableAt_const hmul,
    mvfderiv_fun_mul (f := fun _ => scalar) (g := function) mdifferentiableAt_const hdiff]
  simp only [mvfderiv_const, smul_zero, add_zero, zero_add]

namespace SmoothInitialData

theorem gradient_affine (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hdiff : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) (constant scalar : ℝ) :
    data.gradient (fun x => constant + scalar * function x) point =
      scalar • data.gradient function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [affine_mvfderiv hdiff constant scalar, map_smul]

theorem hessianTensor_affine (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant scalar : ℝ)
    (point : M) (direction vector : SpatialTangent point) :
    data.hessianTensor (fun x => constant + scalar * function x) point direction vector =
      scalar * data.hessianTensor function point direction vector := by
  have hgradient : data.gradient (fun x => constant + scalar * function x) =
      fun x => scalar • data.gradient function x := by
    funext x
    exact data.gradient_affine (hsmooth.mdifferentiableAt (by simp)) constant scalar
  have hdiff := (data.gradient_smooth (hsmooth.contMDiffAt (x := point))).mdifferentiableAt (by simp)
  have hconnection := data.connection.isCovariantDerivativeOnUniv.smul_const scalar hdiff
  simp only [hessianTensor, hgradient]
  change data.metric.inner point (data.connection (scalar • data.gradient function) point direction) vector = _
  rw [hconnection]
  simp only [smul_apply, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]

theorem laplacian_affine (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (constant scalar : ℝ) (point : M) :
    data.laplacian (fun x => constant + scalar * function x) point =
      scalar * data.laplacian function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum function point basis]
  simp_rw [data.hessianTensor_affine function hsmooth constant scalar point]
  rw [Finset.mul_sum]

theorem covectorNorm_add_le (data : SmoothInitialData M) (point : M)
    (first second : SpatialTangent point →L[ℝ] ℝ) :
    data.covectorNorm point (first + second) ≤
      data.covectorNorm point first + data.covectorNorm point second := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact norm_add_le first second

end SmoothInitialData

end

end JSPPenrose
