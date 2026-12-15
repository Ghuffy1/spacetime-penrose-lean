module

public import JSPPenrose.MetricGradient
public import JSPPenrose.CoordinateContractions

/-!
The conformal deformation used in the initial-data reduction is
`g ↦ u⁴ g`, `k ↦ u² k`, for a smooth strictly positive function `u`.
The construction uses the original tangent bundle and manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bornology Bundle Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def conformal (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) : SmoothInitialData M where
  metric := {
    inner point := factor point ^ 4 • data.metric.inner point
    symm point first second := by
      simp only [smul_apply, smul_eq_mul, data.metric.symm point first second]
    pos point vector hvector := by
      change 0 < factor point ^ 4 * data.metric.inner point vector vector
      exact mul_pos (pow_pos (hpositive point) _) (data.metric.pos point vector hvector)
    isVonNBounded point := by
      let scalar := factor point ^ 2
      have hscalar : scalar ≠ 0 := pow_ne_zero _ (hpositive point).ne'
      have hbounded := (data.metric.isVonNBounded point).image
        (scalar⁻¹ • ContinuousLinearMap.id ℝ (SpatialTangent point))
      apply hbounded.subset
      intro vector hvector
      refine ⟨scalar • vector, ?_, ?_⟩
      · change data.metric.inner point (scalar • vector) (scalar • vector) < 1
        change factor point ^ 4 * data.metric.inner point vector vector < 1 at hvector
        simpa only [scalar, map_smul, smul_apply, smul_eq_mul, ← mul_assoc, ← pow_add,
          show (2 : ℕ) + 2 = 4 from rfl] using hvector
      · simp only [smul_apply, ContinuousLinearMap.id_apply,
          smul_smul, inv_mul_cancel₀ hscalar, one_smul]
    contMDiff := (hsmooth.pow 4).smul_section data.metric.contMDiff
  }
  secondFundamentalForm point := factor point ^ 2 • data.secondFundamentalForm point
  tensor_symmetric point first second := by
    simp only [smul_apply, smul_eq_mul, data.tensor_symmetric point first second]
  tensor_smooth := (hsmooth.pow 2).smul_section data.tensor_smooth
  compact_boundary := data.compact_boundary

theorem conformal_metric_inner (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (first second : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).metric.inner point first second =
      factor point ^ 4 * data.metric.inner point first second := rfl

theorem conformal_secondFundamentalForm (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (first second : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).secondFundamentalForm point first second =
      factor point ^ 2 * data.secondFundamentalForm point first second := rfl

theorem conformal_timeReverse (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) :
    (data.conformal factor hsmooth hpositive).timeReverse =
      data.timeReverse.conformal factor hsmooth hpositive := by
  dsimp only [conformal, timeReverse]
  congr 1
  funext point
  exact (smul_neg (factor point ^ 2) (data.secondFundamentalForm point)).symm

theorem conformal_tangentNorm (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) (vector : SpatialTangent point) :
    (data.conformal factor hsmooth hpositive).tangentNorm point vector =
      factor point ^ 2 * data.tangentNorm point vector := by
  unfold tangentNorm
  rw [data.conformal_metric_inner]
  rw [Real.sqrt_mul (pow_nonneg (hpositive point).le _)]
  congr 1
  rw [show factor point ^ 4 = (factor point ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

theorem tangentNorm_smul (data : SmoothInitialData M) (point : M) (scalar : ℝ)
    (vector : SpatialTangent point) :
    data.tangentNorm point (scalar • vector) = |scalar| * data.tangentNorm point vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.tangentNorm_eq_bundle_norm, data.tangentNorm_eq_bundle_norm,
    norm_smul, Real.norm_eq_abs]

theorem conformal_gradient (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (function : M → ℝ) (point : M) :
    (data.conformal factor hsmooth hpositive).gradient function point =
      (factor point ^ 4)⁻¹ • data.gradient function point := by
  let transformed := data.conformal factor hsmooth hpositive
  let difference := transformed.gradient function point -
    (factor point ^ 4)⁻¹ • data.gradient function point
  have hpairing (vector : SpatialTangent point) :
      transformed.metric.inner point difference vector = 0 := by
    dsimp only [difference]
    rw [map_sub, sub_apply, transformed.gradient_pairing]
    change mvfderiv (I := 𝓡∂ 3) function point vector -
      factor point ^ 4 * data.metric.inner point
        ((factor point ^ 4)⁻¹ • data.gradient function point) vector = 0
    rw [map_smul, smul_apply, smul_eq_mul, data.gradient_pairing]
    field_simp [(hpositive point).ne']
    ring
  have hzero : difference = 0 := by
    by_contra hnonzero
    exact (transformed.metric.pos point difference hnonzero).ne' (hpairing difference)
  exact sub_eq_zero.mp hzero

theorem conformal_unitGradient (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (function : M → ℝ) (point : M) :
    (data.conformal factor hsmooth hpositive).unitGradient function point =
      (factor point ^ 2)⁻¹ • data.unitGradient function point := by
  let transformed := data.conformal factor hsmooth hpositive
  have hpower : factor point ^ 2 * (factor point ^ 4)⁻¹ = (factor point ^ 2)⁻¹ := by
    field_simp [(hpositive point).ne']
  have hnorm : transformed.tangentNorm point (transformed.gradient function point) =
      (factor point ^ 2)⁻¹ * data.tangentNorm point (data.gradient function point) := by
    rw [conformal_gradient, conformal_tangentNorm, tangentNorm_smul,
      abs_of_pos (inv_pos.mpr (pow_pos (hpositive point) _))]
    rw [← mul_assoc, hpower]
  change (transformed.tangentNorm point (transformed.gradient function point))⁻¹ •
      transformed.gradient function point =
    (factor point ^ 2)⁻¹ •
      ((data.tangentNorm point (data.gradient function point))⁻¹ • data.gradient function point)
  rw [hnorm, conformal_gradient, mul_inv_rev, inv_inv]
  simp only [smul_smul]
  congr 1
  calc
    _ = (data.tangentNorm point (data.gradient function point))⁻¹ *
        (factor point ^ 2 * (factor point ^ 4)⁻¹) := by ring
    _ = _ := by rw [hpower]; ring

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_metricInCoordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (coordinate : SpatialPoint) :
    endChart.metricInCoordinates (data.conformal factor hsmooth hpositive) coordinate =
      factor (endChart.chart.symm coordinate) ^ 4 • endChart.metricInCoordinates data coordinate := rfl

theorem conformal_tensorInCoordinates (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (factor : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (coordinate : SpatialPoint) :
    endChart.tensorInCoordinates (data.conformal factor hsmooth hpositive) coordinate =
      factor (endChart.chart.symm coordinate) ^ 2 • endChart.tensorInCoordinates data coordinate := rfl

end

end JSPPenrose.AsymptoticEnd
