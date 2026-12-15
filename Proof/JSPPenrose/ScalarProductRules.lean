module

public import JSPPenrose.RegularizedComparison

/-!
Product identities for scalar gradients, Hessians and Laplacians of the
actual initial-data metric. The square identity supplies the negative
second-order term in the boundary supersolution.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem gradient_mul (data : SmoothInitialData M) (first second : M → ℝ) (point : M)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point) :
    data.gradient (fun x => first x * second x) point =
      first point • data.gradient second point + second point • data.gradient first point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  unfold gradient
  rw [mvfderiv_fun_mul hfirst hsecond, map_add, map_smul, map_smul]

theorem gradient_square (data : SmoothInitialData M) (function : M → ℝ) (point : M)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    data.gradient (fun x => function x ^ 2) point =
      (2 * function point) • data.gradient function point := by
  rw [show (fun x => function x ^ 2) = (fun x => function x * function x) by
    funext x; exact sq (function x)]
  rw [data.gradient_mul function function point hfunction hfunction]
  simp only [mul_smul, two_smul]

theorem hessianTensor_mul (data : SmoothInitialData M) (first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    (point : M) (direction vector : SpatialTangent point) :
    data.hessianTensor (fun x => first x * second x) point direction vector =
      first point * data.hessianTensor second point direction vector +
        second point * data.hessianTensor first point direction vector +
        mvfderiv (I := 𝓡∂ 3) first point direction * mvfderiv (I := 𝓡∂ 3) second point vector +
        mvfderiv (I := 𝓡∂ 3) second point direction * mvfderiv (I := 𝓡∂ 3) first point vector := by
  have hgradient : data.gradient (fun x => first x * second x) =
      first • data.gradient second + second • data.gradient first := by
    funext x
    exact data.gradient_mul first second x
      (hfirst.mdifferentiableAt (by simp)) (hsecond.mdifferentiableAt (by simp))
  have hfirstGradient := (data.gradient_smooth (hfirst.contMDiffAt (x := point))).mdifferentiableAt (by simp)
  have hsecondGradient := (data.gradient_smooth (hsecond.contMDiffAt (x := point))).mdifferentiableAt (by simp)
  have hfirstProduct := (hfirst.contMDiffAt.smul_section
    (data.gradient_smooth (hsecond.contMDiffAt (x := point)))).mdifferentiableAt (by simp)
  have hsecondProduct := (hsecond.contMDiffAt.smul_section
    (data.gradient_smooth (hfirst.contMDiffAt (x := point)))).mdifferentiableAt (by simp)
  have hadd := data.connection.isCovariantDerivativeOnUniv.add hfirstProduct hsecondProduct
  have hleft := data.connection.isCovariantDerivativeOnUniv.leibniz hsecondGradient
    (hfirst.mdifferentiableAt (by simp))
  have hright := data.connection.isCovariantDerivativeOnUniv.leibniz hfirstGradient
    (hsecond.mdifferentiableAt (by simp))
  simp only [hessianTensor, hgradient]
  rw [hadd, hleft, hright]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply, data.gradient_pairing]
  ring

theorem laplacian_square (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M) :
    data.laplacian (fun x => function x ^ 2) point =
      2 * function point * data.laplacian function point +
        2 * data.tangentNorm point (data.gradient function point) ^ 2 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  have hsum : (∑ i, (mvfderiv (I := 𝓡∂ 3) function point (basis i)) ^ 2) =
      data.tangentNorm point (data.gradient function point) ^ 2 := by
    have hpair (i) : mvfderiv (I := 𝓡∂ 3) function point (basis i) =
        inner ℝ (data.gradient function point) (basis i) := by
      change mvfderiv (I := 𝓡∂ 3) function point (basis i) =
        data.metric.inner point (data.gradient function point) (basis i)
      exact (data.gradient_pairing function point (basis i)).symm
    simp_rw [hpair]
    rw [data.tangentNorm_eq_bundle_norm]
    exact basis.sum_sq_inner_left (data.gradient function point)
  have hterm (i) : data.hessianTensor (fun x => function x ^ 2) point (basis i) (basis i) =
      2 * function point * data.hessianTensor function point (basis i) (basis i) +
        2 * (mvfderiv (I := 𝓡∂ 3) function point (basis i)) ^ 2 := by
    rw [show (fun x => function x ^ 2) = (fun x => function x * function x) by
      funext x; exact sq (function x)]
    rw [data.hessianTensor_mul function function hfunction hfunction]
    ring
  rw [data.laplacian_eq_sum _ point basis, data.laplacian_eq_sum function point basis]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]

theorem laplacian_square_of_zero (data : SmoothInitialData M) (function : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (point : M) (hzero : function point = 0) :
    data.laplacian (fun x => function x ^ 2) point =
      2 * data.tangentNorm point (data.gradient function point) ^ 2 := by
  rw [data.laplacian_square function hfunction point, hzero]
  ring

end

end JSPPenrose.SmoothInitialData
