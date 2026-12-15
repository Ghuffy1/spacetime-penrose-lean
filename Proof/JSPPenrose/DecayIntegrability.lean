module

public import JSPPenrose.AsymptoticIntegrability
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
Integrability of the quadratic tensor-decay terms on the three-dimensional
Euclidean end. The rate threshold is the one in the original JSP statement.
-/

@[expose] public section

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem rpow_neg_le_integrable_weight {a exponent : ℝ} (ha : 1 ≤ a) (hp : 0 ≤ exponent) :
    a ^ (-exponent) ≤ (2 : ℝ) ^ exponent * (1 + a) ^ (-exponent) := by
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  calc
    a ^ (-exponent) = (2 : ℝ) ^ exponent * (2 * a) ^ (-exponent) := by
      rw [Real.mul_rpow (by norm_num) ha0.le, ← mul_assoc,
        ← Real.rpow_add (by norm_num)]
      simp
    _ ≤ (2 : ℝ) ^ exponent * (1 + a) ^ (-exponent) := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hp)

theorem integrableOn_of_power_decay {F : Type*} [NormedAddCommGroup F]
    {f : SpatialPoint → F} {radius exponent constant : ℝ}
    (hradius : 1 ≤ radius) (hexponent : 3 < exponent) (hconstant : 0 ≤ constant)
    (hmeas : AEStronglyMeasurable f ((volume : Measure SpatialPoint).restrict {x | radius < ‖x‖}))
    (hbound : ∀ x : SpatialPoint, radius < ‖x‖ → ‖f x‖ ≤ constant * ‖x‖ ^ (-exponent)) :
    IntegrableOn f {x | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  have hdimension : (Module.finrank ℝ SpatialPoint : ℝ) < exponent := by
    simpa [SpatialPoint] using hexponent
  have hmajorant : Integrable (fun x : SpatialPoint =>
      (constant * (2 : ℝ) ^ exponent) * (1 + ‖x‖) ^ (-exponent)) volume :=
    (integrable_one_add_norm (μ := (volume : Measure SpatialPoint)) hdimension).const_mul _
  apply hmajorant.integrableOn.mono' hmeas
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  intro x hx
  calc
    ‖f x‖ ≤ constant * ‖x‖ ^ (-exponent) := hbound x hx
    _ ≤ constant * ((2 : ℝ) ^ exponent * (1 + ‖x‖) ^ (-exponent)) :=
      mul_le_mul_of_nonneg_left
        (rpow_neg_le_integrable_weight (hradius.trans hx.le) (by linarith)) hconstant
    _ = _ := by ring

theorem TensorDecay.integrableOn_norm_sq {order : ℕ} {rate : ℝ} {field : TensorField}
    (hdecay : TensorDecay order rate field) (hrate : (3 / 2 : ℝ) < rate)
    (smoothRadius : ℝ) (hcontinuous : ContinuousOn field {x | smoothRadius < ‖x‖}) :
    ∃ radius > (0 : ℝ), IntegrableOn (fun x => ‖field x‖ ^ 2)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := tensorDecay_value_bound hdecay
  let R := max 1 (max radius smoothRadius)
  have hR : 1 ≤ R := le_max_left _ _
  have hRradius : radius ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRsmooth : smoothRadius ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hs : MeasurableSet {x : SpatialPoint | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcont : ContinuousOn field {x : SpatialPoint | R < ‖x‖} :=
    hcontinuous.mono fun x hx => hRsmooth.trans_lt hx
  have hmeas : AEStronglyMeasurable (fun x : SpatialPoint => ‖field x‖ ^ 2)
      ((volume : Measure SpatialPoint).restrict {x | R < ‖x‖}) :=
    (hcont.norm.pow 2).aestronglyMeasurable hs
  refine ⟨R, zero_lt_one.trans_le hR, integrableOn_of_power_decay hR
    (show 3 < 2 * rate by linarith) (sq_nonneg constant) hmeas ?_⟩
  intro x hx
  have hx0 : 0 < ‖x‖ := (zero_lt_one.trans_le hR).trans hx
  have hpoint := hbound x (hRradius.trans_lt hx)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc
    ‖field x‖ ^ 2 ≤ (constant * ‖x‖ ^ (-rate)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hpoint 2
    _ = constant ^ 2 * ‖x‖ ^ (-(2 * rate)) := by
      rw [mul_pow, pow_two (‖x‖ ^ (-rate)), ← Real.rpow_add hx0]
      congr 2
      ring

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_radius_tensor_norm_sq_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), IntegrableOn (fun x => ‖endChart.tensorInCoordinates data x‖ ^ 2)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨rate, hrate, _, htensor⟩ := hdecay
  apply htensor.integrableOn_norm_sq (by linarith) endChart.radius
  intro x hx
  have htarget : x ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hx
  exact (endChart.tensorInCoordinates_contDiffAt data htarget).continuousAt.continuousWithinAt

end AsymptoticEnd

end

end JSPPenrose
