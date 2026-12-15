module

public import JSPPenrose.SurfaceConformalConnection

/-!
Finite-dimensional contraction of the conformal connection correction.
The metric derivative and scalar Hessian are explicit pointwise jets.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.Elementwise

def metricJetChristoffel (metric : MetricMatrix) (derivative : Fin 2 → MetricMatrix)
    (upper first second : Fin 2) : ℝ :=
  (∑ lower, metric⁻¹ upper lower *
    (derivative first lower second + derivative second first lower - derivative lower first second)) / 2

def metricJetConformalCorrection (metric : MetricMatrix) (gradient : Fin 2 → ℝ)
    (upper first second : Fin 2) : ℝ :=
  (if upper = second then gradient first else 0) +
    (if upper = first then gradient second else 0) -
      metric first second * ∑ lower, metric⁻¹ upper lower * gradient lower

def metricJetConformalDerivative (metric : MetricMatrix) (derivative : Fin 2 → MetricMatrix)
    (gradient : Fin 2 → ℝ) (hessian : MetricMatrix) (direction upper first second : Fin 2) : ℝ :=
  (if upper = second then hessian direction first else 0) +
    (if upper = first then hessian direction second else 0) -
      derivative direction first second * (∑ lower, metric⁻¹ upper lower * gradient lower) -
      metric first second * (∑ lower, (
        (-(∑ row, ∑ column, metric⁻¹ upper row * derivative direction row column *
          metric⁻¹ column lower)) * gradient lower + metric⁻¹ upper lower * hessian direction lower))

def metricJetConformalRicciCorrection (metric : MetricMatrix) (derivative : Fin 2 → MetricMatrix)
    (gradient : Fin 2 → ℝ) (hessian : MetricMatrix) (first second : Fin 2) : ℝ :=
  ∑ upper, (
    metricJetConformalDerivative metric derivative gradient hessian upper upper second first -
      metricJetConformalDerivative metric derivative gradient hessian second upper upper first +
    (∑ middle, (
      (metricJetChristoffel metric derivative middle second first +
        metricJetConformalCorrection metric gradient middle second first) *
        (metricJetChristoffel metric derivative upper upper middle +
          metricJetConformalCorrection metric gradient upper upper middle) -
      (metricJetChristoffel metric derivative middle upper first +
        metricJetConformalCorrection metric gradient middle upper first) *
        (metricJetChristoffel metric derivative upper second middle +
          metricJetConformalCorrection metric gradient upper second middle) -
      (metricJetChristoffel metric derivative middle second first *
          metricJetChristoffel metric derivative upper upper middle -
        metricJetChristoffel metric derivative middle upper first *
          metricJetChristoffel metric derivative upper second middle))))


theorem metricJetConformalRicciCorrection_eq (metric : MetricMatrix)
    (derivative : Fin 2 → MetricMatrix) (gradient : Fin 2 → ℝ) (hessian : MetricMatrix)
    (hdet : metric.det ≠ 0)
    (hsymmetric : ∀ first second, metric first second = metric second first)
    (hderivative : ∀ direction first second,
      derivative direction first second = derivative direction second first)
    (hhessian : ∀ first second, hessian first second = hessian second first)
    (first second : Fin 2) :
    metricJetConformalRicciCorrection metric derivative gradient hessian first second =
      -metric first second * ∑ row, ∑ column, metric⁻¹ row column *
        (hessian row column - ∑ upper, metricJetChristoffel metric derivative upper row column *
          gradient upper) := by
  have hmetric10 := hsymmetric 1 0
  have hderivative10 (direction : Fin 2) := hderivative direction 1 0
  have hhessian10 := hhessian 1 0
  have hdenominator : metric 0 0 * metric 1 1 - metric 0 1 * metric 0 1 ≠ 0 := by
    simpa only [Matrix.det_fin_two, hmetric10] using hdet
  have hcanonicalDenominator : metric 0 0 * metric 1 1 - metric 0 1 ^ 2 ≠ 0 := by
    simpa only [pow_two] using hdenominator
  have hcanonicalSquare : -(metric 0 0 * metric 1 1 * metric 0 1 ^ 2 * 2) +
      metric 0 0 ^ 2 * metric 1 1 ^ 2 + metric 0 1 ^ 4 ≠ 0 := by
    have hsquare := pow_ne_zero 2 hcanonicalDenominator
    convert hsquare using 1 <;> ring
  fin_cases first <;> fin_cases second
  all_goals
    simp only [metricJetConformalRicciCorrection, metricJetConformalDerivative,
      metricJetConformalCorrection, metricJetChristoffel, Matrix.inv_def,
      Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two,
      Matrix.det_fin_two, Fin.sum_univ_two]
    norm_num
    simp only [hmetric10, hderivative10, hhessian10]
    field_simp [hdenominator, hcanonicalDenominator, hcanonicalSquare]
    ring_nf

end

end JSPPenrose.SurfaceCalculus
