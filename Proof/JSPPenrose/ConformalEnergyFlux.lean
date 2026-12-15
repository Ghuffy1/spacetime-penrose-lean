module

public import JSPPenrose.ConformalMomentumLimit
public import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
Scaling a metric by a scalar function changes its coordinate energy flux
by a radial derivative and terms quadratic in the asymptotic errors.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

def radialDerivative (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ index, partialDerivative index function point * (point index / ‖point‖)

theorem norm_partialDerivative_le (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) :
    ‖partialDerivative index function point‖ ≤ ‖fderiv ℝ function point‖ := by
  simpa [partialDerivative, spatialDirection]
    using (fderiv ℝ function point).le_opNorm (spatialDirection index)

theorem partialDerivative_pow {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hdiff : DifferentiableAt ℝ function point) (power : ℕ) (index : SpatialIndex) :
    partialDerivative index (fun coordinate => function coordinate ^ power) point =
      (power : ℝ) * function point ^ (power - 1) * partialDerivative index function point := by
  unfold partialDerivative
  rw [fderiv_fun_pow power hdiff]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]

theorem radialDerivative_pow {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hdiff : DifferentiableAt ℝ function point) (power : ℕ) :
    radialDerivative (fun coordinate => function coordinate ^ power) point =
      (power : ℝ) * function point ^ (power - 1) * radialDerivative function point := by
  unfold radialDerivative
  simp_rw [partialDerivative_pow hdiff power, mul_assoc]
  simp only [Finset.mul_sum]

theorem norm_radialDerivative_le (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (hpoint : 0 < ‖point‖) :
    ‖radialDerivative function point‖ ≤ 3 * ‖fderiv ℝ function point‖ := by
  unfold radialDerivative
  calc
    _ ≤ ∑ _i : SpatialIndex, ‖fderiv ℝ function point‖ := by
      apply norm_sum_le_of_le
      intro i _
      rw [norm_mul]
      simpa only [mul_one] using mul_le_mul (norm_partialDerivative_le function point i)
        (norm_radialCoordinate_le hpoint i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [Finset.sum_const]

theorem radialDerivative_continuousAt {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hsmooth : ContDiffAt ℝ ∞ function point) (hpoint : point ≠ 0) :
    ContinuousAt (radialDerivative function) point := by
  apply continuousAt_radialContraction _ hpoint
  intro index
  exact ((hsmooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt

theorem norm_energyFluxIntegrand_le {metric : TensorField} {point : SpatialPoint}
    (hdiff : DifferentiableAt ℝ metric point) (hpoint : 0 < ‖point‖) :
    ‖energyFluxIntegrand metric point‖ ≤ 18 * ‖fderiv ℝ metric point‖ := by
  unfold energyFluxIntegrand
  calc
    _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, 2 * ‖fderiv ℝ metric point‖ := by
      apply norm_sum_le_of_le
      intro i _
      apply norm_sum_le_of_le
      intro j _
      rw [norm_mul]
      have hbracket :
          ‖partialDerivative j (fun y => metric y i j) point -
            partialDerivative i (fun y => metric y j j) point‖ ≤ 2 * ‖fderiv ℝ metric point‖ := by
        apply (norm_sub_le _ _).trans
        linarith [norm_partialDerivative_tensorEntry_le hdiff j i j,
          norm_partialDerivative_tensorEntry_le hdiff i j j]
      calc
        _ ≤ (2 * ‖fderiv ℝ metric point‖) * 1 :=
          mul_le_mul hbracket (norm_radialCoordinate_le hpoint i) (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    _ = _ := by simp [Finset.sum_const]; ring

theorem energyFluxIntegrand_smul_remainder {metric : TensorField}
    {weight : SpatialPoint → ℝ} {point : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric point) (hweight : DifferentiableAt ℝ weight point) :
    energyFluxIntegrand (fun coordinate => weight coordinate • metric coordinate) point -
        energyFluxIntegrand metric point + 2 * radialDerivative weight point =
      (weight point - 1) * energyFluxIntegrand metric point +
        ∑ i, ∑ j, (partialDerivative j weight point * (metric point i j - (1 : CovariantTensor) i j) -
          partialDerivative i weight point * (metric point j j - (1 : CovariantTensor) j j)) *
            (point i / ‖point‖) := by
  have hentry (i j : SpatialIndex) : DifferentiableAt ℝ (fun coordinate => metric coordinate i j) point :=
    (tensorEntryMap i j).differentiableAt.comp point hmetric
  have hscaled (i j a : SpatialIndex) :
      partialDerivative a (fun coordinate => (weight coordinate • metric coordinate) i j) point =
        partialDerivative a weight point * metric point i j +
          weight point * partialDerivative a (fun coordinate => metric coordinate i j) point := by
    simpa only [Matrix.smul_apply, smul_eq_mul] using partialDerivative_mul hweight (hentry i j) a
  have hflat :
      (∑ i, ∑ j, (partialDerivative j weight point * (1 : CovariantTensor) i j -
          partialDerivative i weight point * (1 : CovariantTensor) j j) * (point i / ‖point‖)) =
        -2 * radialDerivative weight point := by
    simp [Matrix.one_apply, Fin.sum_univ_succ, radialDerivative]
    ring
  unfold energyFluxIntegrand
  simp_rw [hscaled]
  simp only [mul_sub, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, one_mul] at hflat ⊢
  linear_combination hflat

theorem norm_energyFluxIntegrand_smul_remainder_le {metric : TensorField}
    {weight : SpatialPoint → ℝ} {point : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric point) (hweight : DifferentiableAt ℝ weight point)
    (hpoint : 0 < ‖point‖) :
    ‖energyFluxIntegrand (fun coordinate => weight coordinate • metric coordinate) point -
        energyFluxIntegrand metric point + 2 * radialDerivative weight point‖ ≤
      18 * (‖weight point - 1‖ * ‖fderiv ℝ metric point‖ +
        ‖fderiv ℝ weight point‖ * ‖metric point - 1‖) := by
  rw [energyFluxIntegrand_smul_remainder hmetric hweight]
  have hsum :
      ‖∑ i, ∑ j, (partialDerivative j weight point * (metric point i j - (1 : CovariantTensor) i j) -
          partialDerivative i weight point * (metric point j j - (1 : CovariantTensor) j j)) *
            (point i / ‖point‖)‖ ≤ 18 * ‖fderiv ℝ weight point‖ * ‖metric point - 1‖ := by
    calc
      _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex,
          2 * (‖fderiv ℝ weight point‖ * ‖metric point - 1‖) := by
        apply norm_sum_le_of_le
        intro i _
        apply norm_sum_le_of_le
        intro j _
        rw [norm_mul]
        have hentry (a b : SpatialIndex) :
            ‖metric point a b - (1 : CovariantTensor) a b‖ ≤ ‖metric point - 1‖ :=
          Matrix.norm_apply_le_norm (metric point - 1)
        have hbracket :
            ‖partialDerivative j weight point * (metric point i j - (1 : CovariantTensor) i j) -
              partialDerivative i weight point * (metric point j j - (1 : CovariantTensor) j j)‖ ≤
            2 * (‖fderiv ℝ weight point‖ * ‖metric point - 1‖) := by
          apply (norm_sub_le _ _).trans
          simp only [norm_mul]
          calc
            _ ≤ ‖fderiv ℝ weight point‖ * ‖metric point - 1‖ +
                ‖fderiv ℝ weight point‖ * ‖metric point - 1‖ := by
              gcongr
              · exact norm_partialDerivative_le weight point j
              · exact hentry i j
              · exact norm_partialDerivative_le weight point i
              · exact hentry j j
            _ = _ := by ring
        calc
          _ ≤ (2 * (‖fderiv ℝ weight point‖ * ‖metric point - 1‖)) * 1 :=
            mul_le_mul hbracket (norm_radialCoordinate_le hpoint i) (norm_nonneg _) (by positivity)
          _ = _ := mul_one _
      _ = _ := by simp [Finset.sum_const]; ring
  calc
    _ ≤ ‖(weight point - 1) * energyFluxIntegrand metric point‖ +
        ‖∑ i, ∑ j, (partialDerivative j weight point * (metric point i j - (1 : CovariantTensor) i j) -
          partialDerivative i weight point * (metric point j j - (1 : CovariantTensor) j j)) *
            (point i / ‖point‖)‖ := norm_add_le _ _
    _ ≤ ‖weight point - 1‖ * (18 * ‖fderiv ℝ metric point‖) +
        18 * ‖fderiv ℝ weight point‖ * ‖metric point - 1‖ := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (norm_energyFluxIntegrand_le hmetric hpoint)
        (norm_nonneg _)) hsum
    _ = _ := by ring

end

end JSPPenrose
