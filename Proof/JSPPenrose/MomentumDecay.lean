module

public import JSPPenrose.MomentumRemainder

/-!
Decay and integrability of the momentum-flux remainder under the original
asymptotic hypotheses, with one common decay exponent for the metric and tensor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_momentumFluxRemainder_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      endChart.radius ≤ radius ∧ ∀ x : SpatialPoint, radius < ‖x‖ → ∀ i : SpatialIndex,
        ‖momentumFluxRemainder (endChart.metricInCoordinates data)
          (endChart.tensorInCoordinates data) x i‖ ≤ constant * ‖x‖ ^ (-(2 * (rate + 1))) := by
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  obtain ⟨rate, hrate, hmetricDecay, htensorDecay⟩ := hdecay
  obtain ⟨metricConstant, hmc, metricRadius, _, hmetricBound⟩ := hmetricDecay
  obtain ⟨tensorConstant, htc, tensorRadius, _, htensorBound⟩ := htensorDecay
  let constant := 36 * metricConstant + tensorConstant
  have hc : 0 < constant := by dsimp [constant]; positivity
  have hmcC : metricConstant ≤ constant := by dsimp [constant]; linarith
  have h6mcC : 6 * metricConstant ≤ constant := by dsimp [constant]; linarith
  have h9mcC : 9 * metricConstant ≤ constant := by dsimp [constant]; linarith
  have h36mcC : 36 * metricConstant ≤ constant := by dsimp [constant]; linarith
  have htcC : tensorConstant ≤ constant := by dsimp [constant]; linarith
  let radius := max 1 (max metricRadius (max tensorRadius (max inverseRadius endChart.radius)))
  have hRone : 1 ≤ radius := le_max_left _ _
  have hRm : metricRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hRt : tensorRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRi : inverseRadius ≤ radius :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hRe : endChart.radius ≤ radius :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨rate, hrate, 225 * constant ^ 2 + 27 * constant ^ 3, by positivity,
    radius, zero_lt_one.trans_le hRone, hRe, ?_⟩
  intro x hx i
  have hxone : 1 ≤ ‖x‖ := hRone.trans hx.le
  have hxzero : 0 < ‖x‖ := zero_lt_one.trans_le hxone
  have htarget : x ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hRe.trans_lt hx
  have hmetric := endChart.metricInCoordinates_contDiffAt data htarget
  have htensor := endChart.tensorInCoordinates_contDiffAt data htarget
  have hdet := (endChart.metricInCoordinates_posDef data htarget).det_pos.ne'
  have hinv := hinverse x (hRi.trans_lt hx)
  have hg0 : ‖endChart.metricInCoordinates data x - 1‖ ≤ metricConstant * ‖x‖ ^ (-rate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hmetricBound 0 (by norm_num) x (hRm.trans_lt hx)
  have hg1 : ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ ≤
      metricConstant * ‖x‖ ^ (-(rate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hmetricBound 1 (by norm_num) x (hRm.trans_lt hx)
  have hk0 : ‖endChart.tensorInCoordinates data x‖ ≤ tensorConstant * ‖x‖ ^ (-(rate + 1)) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      htensorBound 0 (by norm_num) x (hRt.trans_lt hx)
  have hk1 : ‖fderiv ℝ (endChart.tensorInCoordinates data) x‖ ≤
      tensorConstant * ‖x‖ ^ (-(rate + 2)) := by
    have h := htensorBound 1 (by norm_num) x (hRt.trans_lt hx)
    simpa only [norm_iteratedFDeriv_one, Nat.cast_one, add_assoc, one_add_one_eq_two] using h
  let gap := constant * ‖x‖ ^ (-rate)
  let bound := constant * ‖x‖ ^ (-(rate + 1))
  let derivativeBound := constant * ‖x‖ ^ (-(rate + 2))
  have hgap : 0 ≤ gap := by dsimp [gap]; positivity
  have hb : 0 ≤ bound := by dsimp [bound]; positivity
  have hmetricGap : ‖endChart.metricInCoordinates data x - 1‖ ≤ gap :=
    hg0.trans (mul_le_mul_of_nonneg_right hmcC (Real.rpow_nonneg hxzero.le _))
  have hinverseGap : ‖(endChart.metricInCoordinates data x)⁻¹ - 1‖ ≤ gap := by
    calc
      _ ≤ 3 * ‖(endChart.metricInCoordinates data x)⁻¹‖ *
          ‖endChart.metricInCoordinates data x - 1‖ := norm_inverse_sub_one_le _ hdet
      _ ≤ 3 * 2 * (metricConstant * ‖x‖ ^ (-rate)) := by gcongr
      _ = (6 * metricConstant) * ‖x‖ ^ (-rate) := by ring
      _ ≤ gap := mul_le_mul_of_nonneg_right h6mcC (Real.rpow_nonneg hxzero.le _)
  have hmetricDerivative : ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ ≤ bound :=
    hg1.trans (mul_le_mul_of_nonneg_right hmcC (Real.rpow_nonneg hxzero.le _))
  have hinverseDerivative (j : SpatialIndex) :
      ‖tensorPartialDerivative j (fun y => (endChart.metricInCoordinates data y)⁻¹) x‖ ≤ bound := by
    calc
      _ ≤ 9 * ‖(endChart.metricInCoordinates data x)⁻¹‖ ^ 2 *
          ‖tensorPartialDerivative j (endChart.metricInCoordinates data) x‖ :=
        norm_tensorPartialDerivative_inverse_le hmetric hdet j
      _ ≤ 9 * 2 ^ 2 * (metricConstant * ‖x‖ ^ (-(rate + 1))) := by
        gcongr
        exact (tensorPartialDerivative_norm_le (hmetric.differentiableAt (by simp)) j).trans hg1
      _ = (36 * metricConstant) * ‖x‖ ^ (-(rate + 1)) := by ring
      _ ≤ bound := mul_le_mul_of_nonneg_right h36mcC (Real.rpow_nonneg hxzero.le _)
  have hconnection (a j k : SpatialIndex) :
      ‖coordinateChristoffel (endChart.metricInCoordinates data) x a j k‖ ≤ bound := by
    calc
      _ ≤ (9 / 2 : ℝ) * ‖(endChart.metricInCoordinates data x)⁻¹‖ *
          ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ :=
        norm_coordinateChristoffel_le (hmetric.differentiableAt (by simp)) a j k
      _ ≤ (9 / 2 : ℝ) * 2 * (metricConstant * ‖x‖ ^ (-(rate + 1))) := by gcongr
      _ = (9 * metricConstant) * ‖x‖ ^ (-(rate + 1)) := by ring
      _ ≤ bound := mul_le_mul_of_nonneg_right h9mcC (Real.rpow_nonneg hxzero.le _)
  have htensorValue : ‖endChart.tensorInCoordinates data x‖ ≤ bound :=
    hk0.trans (mul_le_mul_of_nonneg_right htcC (Real.rpow_nonneg hxzero.le _))
  have htensorDerivative : ‖fderiv ℝ (endChart.tensorInCoordinates data) x‖ ≤ derivativeBound :=
    hk1.trans (mul_le_mul_of_nonneg_right htcC (Real.rpow_nonneg hxzero.le _))
  have hgapConstant : gap ≤ constant := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hxone (by linarith : -rate ≤ 0)) hc.le).trans_eq (mul_one _)
  have hproduct : gap * derivativeBound = constant ^ 2 * ‖x‖ ^ (-(2 * (rate + 1))) := by
    calc
      _ = constant ^ 2 * (‖x‖ ^ (-rate) * ‖x‖ ^ (-(rate + 2))) := by dsimp [gap, derivativeBound]; ring
      _ = _ := by rw [← Real.rpow_add hxzero]; congr 2; ring
  have hsquare : bound ^ 2 = constant ^ 2 * ‖x‖ ^ (-(2 * (rate + 1))) := by
    calc
      _ = constant ^ 2 * (‖x‖ ^ (-(rate + 1)) * ‖x‖ ^ (-(rate + 1))) := by dsimp [bound]; ring
      _ = _ := by rw [← Real.rpow_add hxzero]; congr 2; ring
  have htriple : gap * bound ^ 2 ≤ constant ^ 3 * ‖x‖ ^ (-(2 * (rate + 1))) := by
    calc
      _ ≤ constant * bound ^ 2 := mul_le_mul_of_nonneg_right hgapConstant (sq_nonneg _)
      _ = _ := by rw [hsquare]; ring
  calc
    _ ≤ 63 * gap * derivativeBound + 27 * gap * bound ^ 2 + 162 * bound ^ 2 :=
      norm_momentumFluxRemainder_le hmetric htensor hdet hgap hb hinv hinverseGap hmetricGap
        hmetricDerivative hinverseDerivative hconnection htensorValue htensorDerivative i
    _ ≤ (225 * constant ^ 2 + 27 * constant ^ 3) * ‖x‖ ^ (-(2 * (rate + 1))) := by
      nlinarith [hproduct, hsquare, htriple]

theorem exists_radius_momentumFluxRemainder_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧ ∀ i : SpatialIndex,
      IntegrableOn (fun x => momentumFluxRemainder (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) x i)
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨rate, hrate, constant, hc, decayRadius, _, hrend, hbound⟩ :=
    endChart.exists_momentumFluxRemainder_decay data hdecay
  let radius := max 1 decayRadius
  have hRone : 1 ≤ radius := le_max_left _ _
  have hRdecay : decayRadius ≤ radius := le_max_right _ _
  refine ⟨radius, zero_lt_one.trans_le hRone, hrend.trans hRdecay, ?_⟩
  intro i
  have hs : MeasurableSet {x : SpatialPoint | radius < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcontinuous : ContinuousOn (fun x => momentumFluxRemainder (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x i) {x : SpatialPoint | radius < ‖x‖} := by
    intro x hx
    have htarget : x ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact (hrend.trans hRdecay).trans_lt hx
    exact (contDiffAt_momentumFluxRemainder (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.tensorInCoordinates_contDiffAt data htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos.ne' i).continuousAt.continuousWithinAt
  apply integrableOn_of_power_decay hRone (show 3 < 2 * (rate + 1) by linarith) hc.le
    (hcontinuous.aestronglyMeasurable hs)
  intro x hx
  exact hbound x (hRdecay.trans_lt hx) i

end

end JSPPenrose.AsymptoticEnd
