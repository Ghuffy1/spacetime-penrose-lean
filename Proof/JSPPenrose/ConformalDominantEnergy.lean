module

public import JSPPenrose.ConformalScalarCurvature

/-!
The dual norm in the initial-data metric and its conformal transformation.
The geometric dominant energy condition becomes an exact scalar elliptic
inequality for the positive conformal factor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def covectorNorm (data : SmoothInitialData M) (point : M)
    (covector : SpatialTangent point →L[ℝ] ℝ) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  ‖covector‖

theorem covectorNorm_nonneg (data : SmoothInitialData M) (point : M)
    (covector : SpatialTangent point →L[ℝ] ℝ) : 0 ≤ data.covectorNorm point covector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change 0 ≤ ‖covector‖
  exact ContinuousLinearMap.opNorm_nonneg covector

theorem covectorNorm_smul (data : SmoothInitialData M) (point : M) (scalar : ℝ)
    (covector : SpatialTangent point →L[ℝ] ℝ) :
    data.covectorNorm point (scalar • covector) = |scalar| * data.covectorNorm point covector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change ‖scalar • covector‖ = |scalar| * ‖covector‖
  rw [← (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm.norm_map (scalar • covector),
    ← (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm.norm_map covector,
    map_smul, norm_smul, Real.norm_eq_abs]

theorem covectorNorm_sq_eq_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (data : SmoothInitialData M) (point : M) (covector : SpatialTangent point →L[ℝ] ℝ)
    (basis : Basis ι ℝ (SpatialTangent point)) :
    data.covectorNorm point covector ^ 2 =
      ∑ i, ∑ j, (data.metricInBasis point basis)⁻¹ i j * covector (basis i) * covector (basis j) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hgram : Matrix.gram ℝ basis = data.metricInBasis point basis := rfl
  change ‖covector‖ ^ 2 = _
  rw [← hgram]
  exact MetricContraction.dualNormSq_eq_inverse_gram basis covector

theorem conformal_covectorNorm_sq (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (covector : SpatialTangent point →L[ℝ] ℝ) :
    (data.conformal factor hsmooth hpositive).covectorNorm point covector ^ 2 =
      (factor point ^ 4)⁻¹ * data.covectorNorm point covector ^ 2 := by
  let basis := Module.finBasis ℝ (SpatialTangent point)
  rw [(data.conformal factor hsmooth hpositive).covectorNorm_sq_eq_basis point covector basis,
    data.covectorNorm_sq_eq_basis point covector basis,
    data.conformal_metricInverse_in_basis factor hsmooth hpositive point basis]
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem conformal_covectorNorm (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (covector : SpatialTangent point →L[ℝ] ℝ) :
    (data.conformal factor hsmooth hpositive).covectorNorm point covector =
      (factor point ^ 2)⁻¹ * data.covectorNorm point covector := by
  have hsquares := data.conformal_covectorNorm_sq factor hsmooth hpositive point covector
  have hfactor : 0 ≤ (factor point ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hnonnegative := mul_nonneg hfactor (data.covectorNorm_nonneg point covector)
  have hsquare : ((factor point ^ 2)⁻¹ * data.covectorNorm point covector) ^ 2 =
      (factor point ^ 4)⁻¹ * data.covectorNorm point covector ^ 2 := by
    simp only [inv_pow, mul_pow]
    ring
  nlinarith [(data.conformal factor hsmooth hpositive).covectorNorm_nonneg point covector]

theorem sqrt_intrinsicMomentumNormSq (data : SmoothInitialData M) (point : M) :
    Real.sqrt (data.intrinsicMomentumNormSq point) = data.covectorNorm point (data.momentumCovector point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change Real.sqrt (‖data.momentumCovector point‖ ^ 2) = ‖data.momentumCovector point‖
  exact Real.sqrt_sq (ContinuousLinearMap.opNorm_nonneg (data.momentumCovector point))

theorem conformal_momentumNorm_weighted (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    factor point ^ 5 * Real.sqrt ((data.conformal factor hsmooth hpositive).intrinsicMomentumNormSq point) =
      data.covectorNorm point (factor point • data.momentumCovector point +
        (4 : ℝ) • data.secondFundamentalForm point (data.gradient factor point)) := by
  have hcovector : factor point •
      (data.momentumCovector point + (4 * (factor point)⁻¹) •
        data.secondFundamentalForm point (data.gradient factor point)) =
      factor point • data.momentumCovector point +
        (4 : ℝ) • data.secondFundamentalForm point (data.gradient factor point) := by
    have hscalar : factor point * (4 * (factor point)⁻¹) = 4 := by
      field_simp [(hpositive point).ne']
    rw [smul_add, smul_smul, hscalar]
  have hnorm : data.covectorNorm point (factor point • data.momentumCovector point +
        (4 : ℝ) • data.secondFundamentalForm point (data.gradient factor point)) =
      factor point * data.covectorNorm point (data.momentumCovector point +
        (4 * (factor point)⁻¹) • data.secondFundamentalForm point (data.gradient factor point)) := by
    rw [← hcovector, data.covectorNorm_smul, abs_of_pos (hpositive point)]
  rw [(data.conformal factor hsmooth hpositive).sqrt_intrinsicMomentumNormSq,
    data.conformal_momentumCovector, data.conformal_covectorNorm, data.covectorNorm_smul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (factor point))), hnorm]
  field_simp [(hpositive point).ne']

theorem conformal_intrinsicDominantEnergyAt_iff (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    (data.conformal factor hsmooth hpositive).intrinsicDominantEnergyAt point ↔
      4 * data.laplacian factor point +
        data.covectorNorm point (factor point • data.momentumCovector point +
          (4 : ℝ) • data.secondFundamentalForm point (data.gradient factor point)) ≤
        factor point * data.intrinsicEnergyDensity point := by
  calc
    _ ↔ factor point ^ 5 * Real.sqrt
        ((data.conformal factor hsmooth hpositive).intrinsicMomentumNormSq point) ≤
        factor point ^ 5 * (data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point :=
      (mul_le_mul_iff_right₀ (pow_pos (hpositive point) 5)).symm
    _ ↔ _ := by
      rw [data.conformal_momentumNorm_weighted, data.conformal_intrinsicEnergyDensity_weighted]
      constructor <;> intro h <;> linarith

theorem conformal_satisfiesDominantEnergyCondition_iff (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) :
    (data.conformal factor hsmooth hpositive).SatisfiesDominantEnergyCondition ↔
      ∀ point, 4 * data.laplacian factor point +
        data.covectorNorm point (factor point • data.momentumCovector point +
          (4 : ℝ) • data.secondFundamentalForm point (data.gradient factor point)) ≤
        factor point * data.intrinsicEnergyDensity point := by
  apply forall_congr'
  intro point
  exact data.conformal_intrinsicDominantEnergyAt_iff factor hsmooth hpositive point

end

end JSPPenrose.SmoothInitialData
