module

public import JSPPenrose.Hessian

/-!
Conformal transformation of the scalar Hessian and its metric trace.
The three-dimensional Laplacian formula follows by contraction in the
original metric, using the inverse-metric transformation already proved.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_hessianTensor (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (direction vector : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).hessianTensor function point direction vector =
      data.hessianTensor function point direction vector - (2 * (factor point)⁻¹) *
        (mvfderiv (I := 𝓡∂ 3) factor point direction * mvfderiv (I := 𝓡∂ 3) function point vector +
          mvfderiv (I := 𝓡∂ 3) factor point vector * mvfderiv (I := 𝓡∂ 3) function point direction -
          data.metric.inner point direction vector *
            mvfderiv (I := 𝓡∂ 3) function point (data.gradient factor point)) := by
  rw [(data.conformal factor hsmooth hpositive).hessianTensor_apply_eq_extend hfunction,
    data.hessianTensor_apply_eq_extend hfunction,
    data.conformal_connection_apply factor hsmooth hpositive
      (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint vector)]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, extend_apply_self]
  ring

theorem conformal_laplacian (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point) :
    (data.conformal factor hsmooth hpositive).laplacian function point =
      (factor point ^ 4)⁻¹ * (data.laplacian function point +
        2 * (factor point)⁻¹ * mvfderiv (I := 𝓡∂ 3) function point (data.gradient factor point)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SpatialTangent point)
  have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hunit (index) : data.metric.inner point (basis index) (basis index) = 1 :=
    basis.inner_eq_one index
  have hcontraction : (∑ i, mvfderiv (I := 𝓡∂ 3) factor point (basis i) *
      mvfderiv (I := 𝓡∂ 3) function point (basis i)) =
      mvfderiv (I := 𝓡∂ 3) function point (data.gradient factor point) := by
    rw [data.gradient_eq_sum factor point basis]
    simp only [map_sum, map_smul, smul_eq_mul]
  change (data.conformal factor hsmooth hpositive).intrinsicTrace
    ((data.conformal factor hsmooth hpositive).hessianTensor function) point = _
  rw [data.conformal_intrinsicTrace factor hsmooth hpositive,
    data.intrinsicTrace_eq_sum _ point basis]
  simp_rw [data.conformal_hessianTensor factor hsmooth hpositive hfunction, hunit, one_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdimension]
  rw [hcontraction, ← data.laplacian_eq_sum function point basis]
  ring

end

end JSPPenrose.SmoothInitialData
