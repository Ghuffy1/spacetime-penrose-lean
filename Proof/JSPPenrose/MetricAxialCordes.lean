module

public import JSPPenrose.MetricAxialPrincipal
public import JSPPenrose.AxialPrincipalBounds

/-! A positive axial lower bound gives a uniform Cordes defect for close metrics. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open NormedSpace
open scoped BigOperators RealInnerProductSpace Matrix.Norms.Elementwise
open CompactFlatHessian

private def matrixEntries (matrix : CovariantTensor) :
    EuclideanSpace ℝ (SpatialIndex × SpatialIndex) :=
  WithLp.toLp 2 fun pair => matrix pair.1 pair.2

private theorem matrixEntries_norm_sq (matrix : CovariantTensor) :
    ‖matrixEntries matrix‖ ^ 2 = ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      matrix row column ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [matrixEntries, PiLp.toLp_apply, Fintype.sum_prod_type]

theorem metric_axial_cordes_defect_le
    (inverseMetric : CovariantTensor) (coefficient lower : ℝ)
    (hlower : 0 < lower) (hlowerCoefficient : lower ≤ coefficient) (hcoefficientUpper : coefficient ≤ 1)
    (covector : SpatialPoint) (error : ℝ) (herror : 0 ≤ error) (hsmall : error ≤ lower / 54)
    (hclose : ‖Elliptic.matrixCLM inverseMetric - 1‖ ≤ error) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (metricAxialPrincipal inverseMetric coefficient covector row column -
        (1 : CovariantTensor) row column) ^ 2) ≤ (1 - lower / 2) ^ 2 := by
  have hlowerUpper : lower ≤ 1 := hlowerCoefficient.trans hcoefficientUpper
  have hhalf : error ≤ 1 / 2 := by linarith
  let actual := metricAxialPrincipal inverseMetric coefficient covector
  let flat := axialPrincipalMatrix coefficient (normalize covector)
  have hnormalize : ‖normalize covector‖ ≤ 1 := by
    by_cases hzero : covector = 0
    · simp only [hzero, normalize_zero_eq_zero, norm_zero, zero_le_one]
    · exact (norm_normalize hzero).le
  have herrorSquare : ‖matrixEntries (actual - flat)‖ ^ 2 ≤ (27 * error) ^ 2 := by
    rw [matrixEntries_norm_sq]
    have h := metric_axial_frobenius_difference_le inverseMetric coefficient
      (hlower.le.trans hlowerCoefficient) hcoefficientUpper covector error herror hhalf hclose
    calc
      _ ≤ 729 * error ^ 2 := by simpa only [actual, flat, Matrix.sub_apply] using h
      _ = _ := by ring
  have herrorNorm : ‖matrixEntries (actual - flat)‖ ≤ 27 * error := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp herrorSquare
  have hflatSquare : ‖matrixEntries (flat - 1)‖ ^ 2 ≤ (1 - lower) ^ 2 := by
    rw [matrixEntries_norm_sq]
    simpa only [Matrix.sub_apply] using axial_principal_defect_le coefficient lower
      hlowerCoefficient hcoefficientUpper (normalize covector) hnormalize
  have hflatNorm : ‖matrixEntries (flat - 1)‖ ≤ 1 - lower := by
    exact (sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr hlowerUpper)).mp hflatSquare
  have hdecomposition : matrixEntries (actual - 1) =
      matrixEntries (actual - flat) + matrixEntries (flat - 1) := by
    apply PiLp.ext
    intro pair
    change actual pair.1 pair.2 - (1 : CovariantTensor) pair.1 pair.2 =
      (actual pair.1 pair.2 - flat pair.1 pair.2) +
        (flat pair.1 pair.2 - (1 : CovariantTensor) pair.1 pair.2)
    ring
  have hactualNorm : ‖matrixEntries (actual - 1)‖ ≤ 1 - lower / 2 := by
    rw [hdecomposition]
    have htriangle := norm_add_le (matrixEntries (actual - flat)) (matrixEntries (flat - 1))
    linarith
  have hactualSquare := (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 1 - lower / 2)).mpr hactualNorm
  simpa only [matrixEntries_norm_sq, Matrix.sub_apply] using hactualSquare

end

end JSPPenrose
