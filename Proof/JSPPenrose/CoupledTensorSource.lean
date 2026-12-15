module

public import JSPPenrose.CoupledPrincipalBounds
public import JSPPenrose.CoupledInverseFluxBound
public import JSPPenrose.JangTensorContraction

/-!
Uniform bounds for the tensor and prescribed-value terms of the coupled
scalar equation, including its viscosity-normalized source.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

def coupledTensorTrace [FiniteDimensional ℝ V]
    (lapse : ℝ → ℝ) (height : ℝ) (slope : V) (tensor : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  MetricContraction.trace tensor -
    ((logarithmicSlope lapse height + 4) / heightResponse lapse height slope) *
      tensor (normalizedSlope lapse height slope) (normalizedSlope lapse height slope)

theorem normalizedSlope_norm_le_one (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (height : ℝ) (slope : V) :
    ‖normalizedSlope lapse height slope‖ ≤ 1 := by
  have hdenominator := heightDenominator_pos lapse height slope
  have hroot := Real.sqrt_pos.mpr hdenominator
  have hsquare := Real.sq_sqrt hdenominator.le
  have hproduct : 0 ≤ lapse height * ‖slope‖ := mul_nonneg (hpositive height).le (norm_nonneg _)
  have hproductBound : lapse height * ‖slope‖ ≤ Real.sqrt (heightDenominator lapse height slope) := by
    change Real.sqrt (heightDenominator lapse height slope) ^ 2 =
      1 + lapse height ^ 2 * ‖slope‖ ^ 2 at hsquare
    nlinarith
  rw [normalizedSlope, norm_smul, Real.norm_eq_abs,
    abs_of_pos (fluxWeight_pos lapse hpositive height slope), fluxWeight, div_mul_eq_mul_div]
  exact (div_le_one hroot).mpr hproductBound

theorem prescribedValueTerm_abs_le (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope gradient : V) (bound : ℝ)
    (hlogarithmic : logarithmicSlope lapse height ≤ bound) :
    |fluxWeight lapse height slope * logarithmicSlope lapse height *
        axialCoefficient lapse height slope * inner ℝ gradient slope| ≤ bound * ‖gradient‖ := by
  have hp := logarithmicSlope_nonneg lapse hpositive hmonotone height
  have hb : 0 ≤ bound := hp.trans hlogarithmic
  have hchi := axialCoefficient_pos lapse hpositive hmonotone height slope
  have hchiUpper := axialCoefficient_le_one lapse hpositive hmonotone height slope
  have hnorm := normalizedSlope_norm_le_one lapse hpositive height slope
  have hequal : fluxWeight lapse height slope * logarithmicSlope lapse height *
      axialCoefficient lapse height slope * inner ℝ gradient slope =
      (logarithmicSlope lapse height * axialCoefficient lapse height slope) *
        inner ℝ gradient (normalizedSlope lapse height slope) := by
    rw [normalizedSlope, real_inner_smul_right]
    ring
  rw [hequal, abs_mul, abs_of_nonneg (mul_nonneg hp hchi.le)]
  calc
    _ ≤ (logarithmicSlope lapse height * axialCoefficient lapse height slope) *
        (‖gradient‖ * ‖normalizedSlope lapse height slope‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (mul_nonneg hp hchi.le)
    _ ≤ bound * ‖gradient‖ := by
      have hcoefficient : logarithmicSlope lapse height * axialCoefficient lapse height slope ≤ bound :=
        (mul_le_of_le_one_right hp hchiUpper).trans hlogarithmic
      calc
        _ ≤ bound * (‖gradient‖ * ‖normalizedSlope lapse height slope‖) :=
          mul_le_mul_of_nonneg_right hcoefficient (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ bound * (‖gradient‖ * 1) := by gcongr
        _ = _ := by ring

variable [FiniteDimensional ℝ V]

theorem coupledTensorTrace_abs_le (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V) (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (htensor : ∀ vector, |tensor vector vector| ≤ bound * ‖vector‖ ^ 2) :
    |coupledTensorTrace lapse height slope tensor| ≤ (Module.finrank ℝ V + 1) * bound := by
  let correction := (logarithmicSlope lapse height + 4) / heightResponse lapse height slope
  let vector := normalizedSlope lapse height slope
  have hcoefficient : 0 ≤ correction :=
    div_nonneg (by linarith [logarithmicSlope_nonneg lapse hpositive hmonotone height])
      (heightResponse_pos lapse hpositive hmonotone height slope).le
  have hidentity : correction * ‖vector‖ ^ 2 = 1 - axialCoefficient lapse height slope :=
    coupledPrincipal_correction_norm lapse hpositive hmonotone height slope
  have htrace : |MetricContraction.trace tensor| ≤ Module.finrank ℝ V * bound := by
    rw [MetricContraction.trace_eq_sum tensor (stdOrthonormalBasis ℝ V)]
    calc
      _ ≤ ∑ index, |tensor (stdOrthonormalBasis ℝ V index) (stdOrthonormalBasis ℝ V index)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _index : Fin (Module.finrank ℝ V), bound := by
        apply Finset.sum_le_sum
        intro index _
        simpa only [OrthonormalBasis.norm_eq_one, one_pow, mul_one] using
          htensor (stdOrthonormalBasis ℝ V index)
      _ = Module.finrank ℝ V * bound := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcorrection : |correction * tensor vector vector| ≤ bound := by
    rw [abs_mul, abs_of_nonneg hcoefficient]
    calc
      _ ≤ correction * (bound * ‖vector‖ ^ 2) := mul_le_mul_of_nonneg_left (htensor vector) hcoefficient
      _ = bound * (1 - axialCoefficient lapse height slope) := by rw [← hidentity]; ring
      _ ≤ bound := by nlinarith [axialCoefficient_pos lapse hpositive hmonotone height slope]
  change |MetricContraction.trace tensor - correction * tensor vector vector| ≤ _
  exact (abs_sub _ _).trans (by nlinarith only [htrace, hcorrection])

theorem normalizedViscousSource_abs_le (lapse : ℝ → ℝ)
    (hpositive : ∀ height, 0 < lapse height) (hmonotone : Monotone lapse)
    (height : ℝ) (slope : V) (tensor : V →L[ℝ] V →L[ℝ] ℝ)
    (bound source viscosity : ℝ) (hbound : 0 ≤ bound) (hviscosity : 0 ≤ viscosity)
    (htensor : ∀ vector, |tensor vector vector| ≤ bound * ‖vector‖ ^ 2) :
    |(source - coupledTensorTrace lapse height slope tensor) /
        (fluxWeight lapse height slope + viscosity)| ≤
      (|source| + (Module.finrank ℝ V + 1) * bound) /
        fluxWeight lapse height slope := by
  have hweight := fluxWeight_pos lapse hpositive height slope
  have hdenominator := add_pos_of_pos_of_nonneg hweight hviscosity
  rw [abs_div, abs_of_pos hdenominator]
  calc
    _ ≤ (|source| + |coupledTensorTrace lapse height slope tensor|) /
        (fluxWeight lapse height slope + viscosity) :=
      div_le_div_of_nonneg_right (abs_sub _ _) hdenominator.le
    _ ≤ (|source| + (Module.finrank ℝ V + 1) * bound) /
        (fluxWeight lapse height slope + viscosity) :=
      div_le_div_of_nonneg_right (add_le_add le_rfl
        (coupledTensorTrace_abs_le lapse hpositive hmonotone height slope tensor bound hbound htensor))
        hdenominator.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hweight (le_add_of_nonneg_right hviscosity)

theorem profile_normalizedViscousSource_growth {scale valueBound : ℝ} (hscale : 0 < scale)
    (hvalueBound : 0 ≤ valueBound) (point : ℝ × V) (hvalue : -valueBound ≤ point.1)
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (tensorBound source viscosity : ℝ)
    (htensorBound : 0 ≤ tensorBound) (hviscosity : 0 ≤ viscosity)
    (htensor : ∀ vector, |tensor vector vector| ≤ tensorBound * ‖vector‖ ^ 2) :
    |(source - coupledTensorTrace (profileLapse scale) (profileHeight scale hscale point) point.2 tensor) /
        (fluxWeight (profileLapse scale) (profileHeight scale hscale point) point.2 + viscosity)| ≤
      (|source| + (Module.finrank ℝ V + 1) * tensorBound) *
        inverseFluxBound scale valueBound * (1 + ‖point.2‖) := by
  have hsource := normalizedViscousSource_abs_le (profileLapse scale) (profileLapse_pos scale)
    (profileLapse_monotone hscale.le) (profileHeight scale hscale point) point.2 tensor tensorBound
    source viscosity htensorBound hviscosity htensor
  have hinverse := mul_le_mul_of_nonneg_left
    (profileHeight_inverse_flux_le hscale hvalueBound point hvalue)
    (show 0 ≤ |source| + (Module.finrank ℝ V + 1) * tensorBound by positivity)
  apply hsource.trans
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using hinverse

end

end JSPPenrose.CoupledWarp
