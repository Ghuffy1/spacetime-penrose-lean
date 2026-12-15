module

public import JSPPenrose.FiniteScalarCalculus
public import JSPPenrose.CoordinateDrift

/-!
Affine scalar changes preserve the Hessian and Laplacian identities
for twice continuously differentiable functions. Negation therefore
reverses the sign of the drift Laplacian at this regularity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem hessianTensor_affine_two (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) (constant scalar : ℝ)
    (point : M) (direction vector : SpatialTangent point) :
    data.hessianTensor (fun other => constant + scalar * function other) point direction vector =
      scalar * data.hessianTensor function point direction vector := by
  have hgradient : data.gradient (fun other => constant + scalar * function other) =
      fun other => scalar • data.gradient function other := by
    funext other
    exact data.gradient_affine (hsmooth.mdifferentiableAt (by norm_num)) constant scalar
  have hdiff := (data.gradient_contMDiffAt_one (hsmooth.contMDiffAt (x := point))).mdifferentiableAt
    (by norm_num)
  have hconnection := data.connection.isCovariantDerivativeOnUniv.smul_const scalar hdiff
  simp only [hessianTensor, hgradient]
  change data.metric.inner point (data.connection (scalar • data.gradient function) point direction) vector = _
  rw [hconnection]
  simp only [smul_apply, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply]

theorem laplacian_affine_two (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function) (constant scalar : ℝ) (point : M) :
    data.laplacian (fun other => constant + scalar * function other) point =
      scalar * data.laplacian function point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum function point basis]
  simp_rw [data.hessianTensor_affine_two function hsmooth constant scalar point]
  rw [Finset.mul_sum]

theorem driftLaplacian_neg_two (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function)
    (vector : SpatialVectorField M) (point : M) :
    data.driftLaplacian vector (fun other => -function other) point =
      -data.driftLaplacian vector function point := by
  have hlap : data.laplacian (fun other => -function other) point =
      -data.laplacian function point := by
    simpa only [zero_add, neg_one_mul] using data.laplacian_affine_two function hsmooth 0 (-1) point
  simp only [driftLaplacian, hlap, mvfderiv_fun_neg, neg_apply]
  ring

end

end JSPPenrose.SmoothInitialData
