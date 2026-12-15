module

public import JSPPenrose.CurvatureDivergence

/-!
Integrability of the quadratic scalar-curvature remainder and of the
coordinate divergence on the asymptotic end.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open MeasureTheory
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

theorem norm_spatialDoubleSum_le (f : SpatialIndex → SpatialIndex → ℝ) {bound : ℝ}
    (hbound : ∀ i j, ‖f i j‖ ≤ bound) : ‖∑ i, ∑ j, f i j‖ ≤ 9 * bound := by
  calc
    _ ≤ ∑ _i : SpatialIndex, ∑ _j : SpatialIndex, bound := by
      apply norm_sum_le_of_le
      intro i _
      exact norm_sum_le_of_le _ (fun j _ => hbound i j)
    _ = _ := by simp [Finset.sum_const]; ring

theorem norm_scalarCurvatureQuadraticRemainder_le {metric : TensorField} {x : SpatialPoint}
    {bound : ℝ} (hbound : 0 ≤ bound) (hinverse : ‖(metric x)⁻¹‖ ≤ 2)
    (hpartial : ∀ m, ‖tensorPartialDerivative m (fun y => (metric y)⁻¹) x‖ ≤ bound)
    (hΓ : ∀ a i j, ‖coordinateChristoffel metric x a i j‖ ≤ bound) :
    ‖scalarCurvatureQuadraticRemainder metric x‖ ≤ 378 * bound ^ 2 := by
  have hproduct (a i j b k l : SpatialIndex) :
      ‖coordinateChristoffel metric x a i j * coordinateChristoffel metric x b k l‖ ≤ bound ^ 2 := by
    rw [norm_mul, pow_two]
    exact mul_le_mul (hΓ a i j) (hΓ b k l) (norm_nonneg _) hbound
  have hderivativeProduct (m p q a i j : SpatialIndex) :
      ‖partialDerivative m (fun y => (metric y)⁻¹ p q) x *
        coordinateChristoffel metric x a i j‖ ≤ bound ^ 2 := by
    have hd : ‖partialDerivative m (fun y => (metric y)⁻¹ p q) x‖ ≤ bound :=
      (Matrix.norm_apply_le_norm (tensorPartialDerivative m (fun y => (metric y)⁻¹) x)).trans
        (hpartial m)
    rw [norm_mul, pow_two]
    exact mul_le_mul hd (hΓ a i j) (norm_nonneg _) hbound
  have hinner (i j : SpatialIndex) :
      ‖∑ a, ∑ b, (coordinateChristoffel metric x a a b * coordinateChristoffel metric x b i j -
        coordinateChristoffel metric x a j b * coordinateChristoffel metric x b i a)‖ ≤
      18 * bound ^ 2 := by
    calc
      _ ≤ 9 * (2 * bound ^ 2) := by
        apply norm_spatialDoubleSum_le
        intro a b
        calc
          _ ≤ ‖coordinateChristoffel metric x a a b * coordinateChristoffel metric x b i j‖ +
              ‖coordinateChristoffel metric x a j b * coordinateChristoffel metric x b i a‖ :=
            norm_sub_le _ _
          _ ≤ bound ^ 2 + bound ^ 2 := add_le_add (hproduct a a b b i j) (hproduct a j b b i a)
          _ = _ := by ring
      _ = _ := by ring
  have hcurvature : ‖∑ i, ∑ j, (metric x)⁻¹ i j *
      ∑ a, ∑ b, (coordinateChristoffel metric x a a b * coordinateChristoffel metric x b i j -
        coordinateChristoffel metric x a j b * coordinateChristoffel metric x b i a)‖ ≤
      324 * bound ^ 2 := by
    calc
      _ ≤ 9 * (36 * bound ^ 2) := by
        apply norm_spatialDoubleSum_le
        intro i j
        rw [norm_mul]
        calc
          _ ≤ 2 * (18 * bound ^ 2) := mul_le_mul
            ((Matrix.norm_apply_le_norm _).trans hinverse) (hinner i j) (norm_nonneg _) (by norm_num)
          _ = _ := by ring
      _ = _ := by ring
  have hmetricDerivative : ‖∑ m,
      ((∑ i, ∑ j, partialDerivative m (fun y => (metric y)⁻¹ i j) x *
        coordinateChristoffel metric x m i j) -
      ∑ i, ∑ a, partialDerivative m (fun y => (metric y)⁻¹ i m) x *
        coordinateChristoffel metric x a i a)‖ ≤ 54 * bound ^ 2 := by
    calc
      _ ≤ ∑ _m : SpatialIndex, 18 * bound ^ 2 := by
        apply norm_sum_le_of_le
        intro m _
        calc
          _ ≤ ‖∑ i, ∑ j, partialDerivative m (fun y => (metric y)⁻¹ i j) x *
                coordinateChristoffel metric x m i j‖ +
              ‖∑ i, ∑ a, partialDerivative m (fun y => (metric y)⁻¹ i m) x *
                coordinateChristoffel metric x a i a‖ := norm_sub_le _ _
          _ ≤ 9 * bound ^ 2 + 9 * bound ^ 2 := add_le_add
            (norm_spatialDoubleSum_le _ (fun i j => hderivativeProduct m i j m i j))
            (norm_spatialDoubleSum_le _ (fun i a => hderivativeProduct m i m a i a))
          _ = _ := by ring
      _ = _ := by simp [Finset.sum_const]; ring
  unfold scalarCurvatureQuadraticRemainder
  exact (norm_sub_le _ _).trans ((add_le_add hcurvature hmetricDerivative).trans (by ring_nf; rfl))

theorem contDiffAt_scalarCurvatureQuadraticRemainder {metric : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (hdet : (metric x).det ≠ 0) :
    ContDiffAt ℝ ∞ (scalarCurvatureQuadraticRemainder metric) x := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => (metric y)⁻¹ i j) x :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp x hinverse
  have hd (m i j : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative m (fun y => (metric y)⁻¹ i j)) x :=
    ((hentry i j).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hΓ (a i j : SpatialIndex) := contDiffAt_coordinateChristoffel hmetric hdet a i j
  unfold scalarCurvatureQuadraticRemainder
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hentry i j).mul (ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((hΓ a a b).mul (hΓ b i j)).sub ((hΓ a j b).mul (hΓ b i a)))).sub
    (ContDiffAt.sum fun m _ =>
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hd m i j).mul (hΓ m i j)).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => (hd m i m).mul (hΓ a i a)))

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem exists_radius_curvatureRemainder_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (scalarCurvatureQuadraticRemainder (endChart.metricInCoordinates data))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨rate, hrate, constant, hc, decayRadius, _, hrend, hbound⟩ :=
    endChart.exists_inverseMetric_and_connection_decay data hdecay
  obtain ⟨inverseRadius, _, hinverse⟩ := endChart.exists_radius_inverseMetric_bound data hdecay
  let radius := max 1 (max decayRadius inverseRadius)
  have hr1 : 1 ≤ radius := le_max_left _ _
  have hrdecay : decayRadius ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hrinverse : inverseRadius ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have htarget : {x : SpatialPoint | radius < ‖x‖} ⊆ endChart.chart.target := by
    intro x hx
    rw [endChart.chart_target]
    exact (hrend.trans hrdecay).trans_lt hx
  have hcont : ContinuousOn (scalarCurvatureQuadraticRemainder (endChart.metricInCoordinates data))
      {x : SpatialPoint | radius < ‖x‖} := by
    intro x hx
    exact (contDiffAt_scalarCurvatureQuadraticRemainder
      (endChart.metricInCoordinates_contDiffAt data (htarget hx))
      (endChart.metricInCoordinates_posDef data (htarget hx)).det_pos.ne').continuousAt.continuousWithinAt
  refine ⟨radius, zero_lt_one.trans_le hr1, hrend.trans hrdecay, ?_⟩
  apply integrableOn_of_power_decay hr1 (show 3 < 2 * (rate + 1) by linarith)
    (show 0 ≤ 378 * constant ^ 2 by positivity)
    (hcont.aestronglyMeasurable (isOpen_lt continuous_const continuous_norm).measurableSet)
  intro x hx
  have hx0 : 0 < ‖x‖ := (zero_lt_one.trans_le hr1).trans hx
  have hpoint := hbound x (hrdecay.trans_lt hx)
  calc
    _ ≤ 378 * (constant * ‖x‖ ^ (-(rate + 1))) ^ 2 :=
      norm_scalarCurvatureQuadraticRemainder_le (by positivity)
        (hinverse x (hrinverse.trans_lt hx)) hpoint.2.2.1 hpoint.2.2.2
    _ = (378 * constant ^ 2) * ‖x‖ ^ (-(2 * (rate + 1))) := by
      rw [mul_pow, pow_two (‖x‖ ^ (-(rate + 1))), ← Real.rpow_add hx0]
      have hexp : -(rate + 1) + -(rate + 1) = -(2 * (rate + 1)) := by ring
      rw [hexp]
      ring

variable [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_radius_scalarCurvatureDivergence_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      IntegrableOn (scalarCurvatureDivergence (endChart.metricInCoordinates data))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨r₁, hr₁, hrend, hQ⟩ := endChart.exists_radius_curvatureRemainder_integrable data hdecay
  obtain ⟨r₂, _, _, _, hscalar⟩ :=
    endChart.exists_radius_energy_and_scalarCurvature_integrable data hdecay hconstraints
  let radius := max r₁ r₂
  have hr₁R : r₁ ≤ radius := le_max_left _ _
  have hr₂R : r₂ ≤ radius := le_max_right _ _
  have hQR : IntegrableOn (scalarCurvatureQuadraticRemainder (endChart.metricInCoordinates data))
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    hQ.mono_set (fun x hx => hr₁R.trans_lt hx)
  have hscalarR : IntegrableOn (coordinateScalarCurvature (endChart.metricInCoordinates data))
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    hscalar.mono_set (fun x hx => hr₂R.trans_lt hx)
  refine ⟨radius, hr₁.trans_le hr₁R, hrend.trans hr₁R, ?_⟩
  apply (hscalarR.sub hQR).congr
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  intro x hx
  have htarget : x ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact (hrend.trans hr₁R).trans_lt hx
  have hidentity := scalarCurvature_eq_divergence_add_remainder
    (endChart.metricInCoordinates_contDiffAt data htarget)
    (endChart.metricInCoordinates_posDef data htarget).det_pos.ne'
  dsimp
  linarith

end AsymptoticEnd

end

end JSPPenrose
