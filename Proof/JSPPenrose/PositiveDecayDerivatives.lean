module

public import JSPPenrose.PositiveDecayWeight

/-!
First and second derivatives of the smooth radial weights. The resulting
decay estimates also apply to the positive weights glued across the compact
core, since their coordinate representatives agree with a radial weight on
an exterior neighborhood.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem euclideanDecayWeight_hasFDerivAt (rate : ℝ) (point : SpatialPoint) :
    HasFDerivAt (euclideanDecayWeight rate)
      ((-rate * euclideanDecayWeight (rate + 2) point) • innerSL ℝ point) point := by
  have hbase := (hasFDerivAt_const (1 : ℝ) point).add
    (hasStrictFDerivAt_norm_sq point).hasFDerivAt
  have hpower := hbase.rpow_const (p := -(rate / 2))
    (Or.inl (show (1 : ℝ) + ‖point‖ ^ 2 ≠ 0 by positivity))
  convert! hpower using 1
  ext vector
  simp only [zero_add, euclideanDecayWeight, Pi.add_apply, smul_apply, smul_eq_mul]
  rw [show -((rate + 2) / 2) = -(rate / 2) - 1 by ring]
  ring

theorem euclideanDecayWeight_fderiv (rate : ℝ) (point : SpatialPoint) :
    fderiv ℝ (euclideanDecayWeight rate) point =
      (-rate * euclideanDecayWeight (rate + 2) point) • innerSL ℝ point :=
  (euclideanDecayWeight_hasFDerivAt rate point).fderiv

theorem euclideanDecayWeight_second_fderiv (rate : ℝ) (point : SpatialPoint) :
    fderiv ℝ (fderiv ℝ (euclideanDecayWeight rate)) point =
      (-rate * euclideanDecayWeight (rate + 2) point) •
        (show SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ from innerSL ℝ) +
        ((rate * (rate + 2) * euclideanDecayWeight (rate + 4) point) •
          innerSL ℝ point).smulRight (innerSL ℝ point) := by
  have hcoefficient := (euclideanDecayWeight_hasFDerivAt (rate + 2) point).const_smul (-rate)
  have hproduct := hcoefficient.smul
    (show SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ from innerSL ℝ).hasFDerivAt
  rw [show fderiv ℝ (euclideanDecayWeight rate) =
    (fun x => (-rate * euclideanDecayWeight (rate + 2) x) • innerSL ℝ x) by
      funext x
      exact euclideanDecayWeight_fderiv rate x]
  convert hproduct.fderiv using 1
  simp only [smul_smul]
  congr 2
  ring

theorem euclideanDecayWeight_fderiv_norm (rate : ℝ) (hrate : 0 ≤ rate)
    (point : SpatialPoint) :
    ‖fderiv ℝ (euclideanDecayWeight rate) point‖ =
      rate * euclideanDecayWeight (rate + 2) point * ‖point‖ := by
  rw [euclideanDecayWeight_fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
    abs_neg, abs_of_nonneg hrate,
    abs_of_pos (euclideanDecayWeight_pos (rate + 2) point), innerSL_apply_norm]

theorem euclideanDecayWeight_second_norm_le (rate : ℝ) (hrate : 0 ≤ rate)
    (point : SpatialPoint) :
    ‖iteratedFDeriv ℝ 2 (euclideanDecayWeight rate) point‖ ≤
      rate * euclideanDecayWeight (rate + 2) point +
        rate * (rate + 2) * euclideanDecayWeight (rate + 4) point * ‖point‖ ^ 2 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one,
    euclideanDecayWeight_second_fderiv]
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hrate,
    abs_of_pos (euclideanDecayWeight_pos (rate + 2) point),
    ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (mul_nonneg hrate (by linarith))
      (euclideanDecayWeight_pos (rate + 4) point).le),
    innerSL_apply_norm]
  have hinner := norm_innerSL_le (𝕜 := ℝ) (E := SpatialPoint)
  nlinarith [mul_le_mul_of_nonneg_left hinner
    (mul_nonneg hrate (euclideanDecayWeight_pos (rate + 2) point).le)]

theorem euclideanDecayWeight_derivativeDecay (rate : ℝ) (hrate : 0 ≤ rate) :
    DerivativeDecay 2 rate (euclideanDecayWeight rate) := by
  let constant := 1 + rate + rate * (rate + 3)
  have hc : 0 < constant := by dsimp [constant]; positivity
  refine ⟨constant, hc, 1, by norm_num, ?_⟩
  intro order horder point hpoint
  have hp : 0 < ‖point‖ := lt_trans zero_lt_one hpoint
  have hpower (shift : ℝ) (hshift : 0 ≤ shift) :=
    euclideanDecayWeight_le_rpow (rate + shift) (add_nonneg hrate hshift) point hp
  have hfirstPower : ‖point‖ ^ (-(rate + 2)) * ‖point‖ =
      ‖point‖ ^ (-(rate + 1)) := by
    calc
      _ = ‖point‖ ^ (-(rate + 2) + 1) := by rw [Real.rpow_add hp, Real.rpow_one]
      _ = _ := by congr 1; ring
  have hsecondPower : ‖point‖ ^ (-(rate + 4)) * ‖point‖ ^ 2 =
      ‖point‖ ^ (-(rate + 2)) := by
    calc
      _ = ‖point‖ ^ (-(rate + 4) + 2) := by rw [Real.rpow_add hp, Real.rpow_two]
      _ = _ := by congr 1; ring
  interval_cases order
  · simp only [norm_iteratedFDeriv_zero, Real.norm_of_nonneg
      (euclideanDecayWeight_pos rate point).le, Nat.cast_zero, add_zero]
    exact (euclideanDecayWeight_le_rpow rate hrate point hp).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg point) _)
        (by dsimp [constant]; nlinarith [mul_nonneg hrate (show 0 ≤ rate + 3 by linarith)]))
  · simp only [norm_iteratedFDeriv_one, euclideanDecayWeight_fderiv_norm rate hrate,
      Nat.cast_one]
    calc
      _ ≤ rate * ‖point‖ ^ (-(rate + 2)) * ‖point‖ := by
        gcongr
        exact hpower 2 (by norm_num)
      _ = rate * ‖point‖ ^ (-(rate + 1)) := by rw [mul_assoc, hfirstPower]
      _ ≤ constant * ‖point‖ ^ (-(rate + 1)) := by
        gcongr
        dsimp [constant]
        nlinarith [mul_nonneg hrate (show 0 ≤ rate + 3 by linarith)]
  · simp only [Nat.cast_ofNat]
    calc
      _ ≤ rate * euclideanDecayWeight (rate + 2) point +
          rate * (rate + 2) * euclideanDecayWeight (rate + 4) point * ‖point‖ ^ 2 :=
        euclideanDecayWeight_second_norm_le rate hrate point
      _ ≤ rate * ‖point‖ ^ (-(rate + 2)) +
          rate * (rate + 2) * ‖point‖ ^ (-(rate + 4)) * ‖point‖ ^ 2 := by
        gcongr
        · exact hpower 2 (by norm_num)
        · exact hpower 4 (by norm_num)
      _ = rate * (rate + 3) * ‖point‖ ^ (-(rate + 2)) := by
        rw [mul_assoc (rate * (rate + 2)), hsecondPower]
        ring
      _ ≤ constant * ‖point‖ ^ (-(rate + 2)) := by
        gcongr
        dsimp [constant]
        linarith

theorem DerivativeDecay.congr_tail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {first second : SpatialPoint → F} {order : ℕ} {rate : ℝ}
    (hdecay : DerivativeDecay order rate first) (radius : ℝ)
    (hequal : ∀ point : SpatialPoint, radius < ‖point‖ → first point = second point) :
    DerivativeDecay order rate second := by
  obtain ⟨constant, hc, oldRadius, hr, hbound⟩ := hdecay
  refine ⟨constant, hc, max oldRadius radius, hr.trans_le (le_max_left _ _), ?_⟩
  intro n hn point hpoint
  have htail := (le_max_right oldRadius radius).trans_lt hpoint
  have hneighborhood : first =ᶠ[𝓝 point] second := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds htail] with x hx
    exact hequal x hx
  rw [← (hneighborhood.iteratedFDeriv ℝ n).eq_of_nhds]
  exact hbound n hn point ((le_max_left _ _).trans_lt hpoint)

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem exists_smooth_positive_differentiated_weight (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (rate : ℝ) (hrate : 0 ≤ rate) :
    ∃ weight : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight ∧
      (∀ point, 0 < weight point ∧ weight point ≤ 1) ∧
      DerivativeDecay 2 rate (weight ∘ endChart.chart.symm) := by
  obtain ⟨weight, hsmooth, hvalues, radius, _, _, htail⟩ :=
    endChart.exists_smooth_positive_radial_weight data hdecay rate hrate
  refine ⟨weight, hsmooth, hvalues, ?_⟩
  exact (euclideanDecayWeight_derivativeDecay rate hrate).congr_tail radius
    (fun point hpoint => (htail point hpoint).symm)

end AsymptoticEnd

end

end JSPPenrose
