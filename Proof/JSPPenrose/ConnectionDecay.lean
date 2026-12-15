module

public import JSPPenrose.InverseMetric

/-!
Quantitative decay of the inverse metric, its coordinate derivatives and the
Christoffel symbols of the actual asymptotic metric.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open MeasureTheory
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem norm_partialDerivative_tensorEntry_le {field : TensorField} {x : SpatialPoint}
    (hfield : DifferentiableAt ℝ field x) (i a b : SpatialIndex) :
    ‖partialDerivative i (fun y => field y a b) x‖ ≤ ‖fderiv ℝ field x‖ :=
  (Matrix.norm_apply_le_norm (tensorPartialDerivative i field x)).trans
    (tensorPartialDerivative_norm_le hfield i)

theorem norm_coordinateChristoffel_le {metric : TensorField} {x : SpatialPoint}
    (hmetric : DifferentiableAt ℝ metric x) (a i j : SpatialIndex) :
    ‖coordinateChristoffel metric x a i j‖ ≤
      (9 / 2 : ℝ) * ‖(metric x)⁻¹‖ * ‖fderiv ℝ metric x‖ := by
  have hbracket (l : SpatialIndex) :
      ‖partialDerivative i (fun y => metric y l j) x +
        partialDerivative j (fun y => metric y i l) x -
        partialDerivative l (fun y => metric y i j) x‖ ≤ 3 * ‖fderiv ℝ metric x‖ := by
    calc
      _ ≤ ‖partialDerivative i (fun y => metric y l j) x +
            partialDerivative j (fun y => metric y i l) x‖ +
            ‖partialDerivative l (fun y => metric y i j) x‖ := norm_sub_le _ _
      _ ≤ (‖partialDerivative i (fun y => metric y l j) x‖ +
            ‖partialDerivative j (fun y => metric y i l) x‖) +
            ‖partialDerivative l (fun y => metric y i j) x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖fderiv ℝ metric x‖ + ‖fderiv ℝ metric x‖) + ‖fderiv ℝ metric x‖ := by
        gcongr <;> exact norm_partialDerivative_tensorEntry_le hmetric _ _ _
      _ = _ := by ring
  have hsum : ‖∑ l, (metric x)⁻¹ a l *
      (partialDerivative i (fun y => metric y l j) x +
        partialDerivative j (fun y => metric y i l) x -
        partialDerivative l (fun y => metric y i j) x)‖ ≤
      ∑ _l : SpatialIndex, ‖(metric x)⁻¹‖ * (3 * ‖fderiv ℝ metric x‖) := by
    apply norm_sum_le_of_le
    intro l _
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm _) (hbracket l) (norm_nonneg _) (norm_nonneg _)
  unfold coordinateChristoffel
  rw [norm_div]
  norm_num only [Real.norm_ofNat]
  calc
    _ ≤ (∑ _l : SpatialIndex, ‖(metric x)⁻¹‖ * (3 * ‖fderiv ℝ metric x‖)) / 2 :=
      div_le_div_of_nonneg_right hsum (by norm_num)
    _ = _ := by simp [Finset.sum_const]; ring

theorem contDiffAt_coordinateChristoffel {metric : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (hdet : (metric x).det ≠ 0)
    (a i j : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => coordinateChristoffel metric y a i j) x := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hentry (b c : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => metric y b c) x :=
    (tensorEntryMap b c).contDiff.contDiffAt.comp x hmetric
  have hpartial (l b c : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative l (fun y => metric y b c)) x :=
    ((hentry b c).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold coordinateChristoffel
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro l _
  exact ((tensorEntryMap a l).contDiff.contDiffAt.comp x hinverse).mul
    (((hpartial i l j).add (hpartial j i l)).sub (hpartial l i j))

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_inverseMetric_and_connection_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ rate > (1 / 2 : ℝ), ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
      endChart.radius ≤ radius ∧ ∀ x : SpatialPoint, radius < ‖x‖ →
        ‖(endChart.metricInCoordinates data x)⁻¹ - 1‖ ≤ constant * ‖x‖ ^ (-rate) ∧
        ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ ≤
          constant * ‖x‖ ^ (-(rate + 1)) ∧
        (∀ i : SpatialIndex,
          ‖tensorPartialDerivative i (fun y => (endChart.metricInCoordinates data y)⁻¹) x‖ ≤
            constant * ‖x‖ ^ (-(rate + 1))) ∧
        (∀ a i j : SpatialIndex,
          ‖coordinateChristoffel (endChart.metricInCoordinates data) x a i j‖ ≤
            constant * ‖x‖ ^ (-(rate + 1))) := by
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  obtain ⟨rate, hrate, hmetric, _⟩ := hdecay
  obtain ⟨constant, hc, decayRadius, hr, hbound⟩ := hmetric
  let radius := max decayRadius (max inverseRadius endChart.radius)
  have hrdecay : decayRadius ≤ radius := le_max_left _ _
  have hrinverse : inverseRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrend : endChart.radius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨rate, hrate, 36 * constant, by positivity, radius, hr.trans_le hrdecay, hrend, ?_⟩
  intro x hx
  have htarget : x ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact hrend.trans_lt hx
  have hdet := (endChart.metricInCoordinates_posDef data htarget).det_pos.ne'
  have hsmooth := endChart.metricInCoordinates_contDiffAt data htarget
  have hdiff := hsmooth.differentiableAt (by simp)
  have hinv := hinverse x (hrinverse.trans_lt hx)
  have hvalue : ‖endChart.metricInCoordinates data x - 1‖ ≤ constant * ‖x‖ ^ (-rate) := by
    simpa only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero] using
      hbound 0 (by norm_num) x (hrdecay.trans_lt hx)
  have hfirst : ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ ≤
      constant * ‖x‖ ^ (-(rate + 1)) := by
    simpa only [norm_iteratedFDeriv_one, fderiv_sub_const, Nat.cast_one] using
      hbound 1 (by norm_num) x (hrdecay.trans_lt hx)
  have hpartial (i : SpatialIndex) :
      ‖tensorPartialDerivative i (endChart.metricInCoordinates data) x‖ ≤
        constant * ‖x‖ ^ (-(rate + 1)) :=
    (tensorPartialDerivative_norm_le hdiff i).trans hfirst
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ 3 * ‖(endChart.metricInCoordinates data x)⁻¹‖ *
          ‖endChart.metricInCoordinates data x - 1‖ := norm_inverse_sub_one_le _ hdet
      _ ≤ 3 * 2 * (constant * ‖x‖ ^ (-rate)) := by gcongr
      _ ≤ _ := by nlinarith [Real.rpow_nonneg (norm_nonneg x) (-rate)]
  · exact hfirst.trans (by nlinarith [Real.rpow_nonneg (norm_nonneg x) (-(rate + 1))])
  · intro i
    calc
      _ ≤ 9 * ‖(endChart.metricInCoordinates data x)⁻¹‖ ^ 2 *
          ‖tensorPartialDerivative i (endChart.metricInCoordinates data) x‖ :=
        norm_tensorPartialDerivative_inverse_le hsmooth hdet i
      _ ≤ 9 * 2 ^ 2 * (constant * ‖x‖ ^ (-(rate + 1))) := by
        gcongr
        exact hpartial i
      _ = _ := by ring
  · intro a i j
    calc
      _ ≤ (9 / 2 : ℝ) * ‖(endChart.metricInCoordinates data x)⁻¹‖ *
          ‖fderiv ℝ (endChart.metricInCoordinates data) x‖ :=
        norm_coordinateChristoffel_le hdiff a i j
      _ ≤ (9 / 2 : ℝ) * 2 * (constant * ‖x‖ ^ (-(rate + 1))) := by gcongr
      _ ≤ _ := by nlinarith [Real.rpow_nonneg (norm_nonneg x) (-(rate + 1))]

theorem exists_radius_christoffel_products_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), ∀ a i j b k l : SpatialIndex,
      IntegrableOn (fun x => coordinateChristoffel (endChart.metricInCoordinates data) x a i j *
        coordinateChristoffel (endChart.metricInCoordinates data) x b k l)
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨rate, hrate, constant, _, radius, _, hrend, hbound⟩ :=
    endChart.exists_inverseMetric_and_connection_decay data hdecay
  let R := max 1 radius
  have hR : 1 ≤ R := le_max_left _ _
  have hrR : radius ≤ R := le_max_right _ _
  have hs : MeasurableSet {x : SpatialPoint | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hcont (a i j : SpatialIndex) : ContinuousOn
      (fun x => coordinateChristoffel (endChart.metricInCoordinates data) x a i j)
      {x : SpatialPoint | R < ‖x‖} := by
    intro x hx
    have htarget : x ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact (hrend.trans hrR).trans_lt hx
    exact (contDiffAt_coordinateChristoffel
      (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos.ne' a i j).continuousAt.continuousWithinAt
  refine ⟨R, zero_lt_one.trans_le hR, ?_⟩
  intro a i j b k l
  apply integrableOn_of_power_decay hR (show 3 < 2 * (rate + 1) by linarith)
    (sq_nonneg constant) (((hcont a i j).mul (hcont b k l)).aestronglyMeasurable hs)
  intro x hx
  have hx0 : 0 < ‖x‖ := (zero_lt_one.trans_le hR).trans hx
  have hΓ := (hbound x (hrR.trans_lt hx)).2.2.2
  simp only [Pi.mul_apply]
  rw [norm_mul]
  calc
    _ ≤ (constant * ‖x‖ ^ (-(rate + 1))) * (constant * ‖x‖ ^ (-(rate + 1))) :=
      mul_le_mul (hΓ a i j) (hΓ b k l) (norm_nonneg _) ((norm_nonneg _).trans (hΓ a i j))
    _ = constant ^ 2 * ‖x‖ ^ (-(2 * (rate + 1))) := by
      rw [← pow_two, mul_pow, pow_two (‖x‖ ^ (-(rate + 1))), ← Real.rpow_add hx0]
      congr 2
      ring

end AsymptoticEnd

end

end JSPPenrose
