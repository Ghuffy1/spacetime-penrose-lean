module

public import JSPPenrose.CoordinateDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
Consequences at infinity of the original differentiated decay assumptions.
These identify the Euclidean limiting metric and volume density needed for
the integrability and ADM-limit arguments.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology Matrix.Norms.Elementwise

theorem TensorDecay.iteratedFDeriv_tendsto_zero {order derivativeOrder : ℕ}
    {rate : ℝ} {field : TensorField} (hdecay : TensorDecay order rate field)
    (hderivativeOrder : derivativeOrder ≤ order) (hrate : 0 < rate) :
    Tendsto (iteratedFDeriv ℝ derivativeOrder field) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨constant, _, radius, _, hbound⟩ := hdecay
  apply squeeze_zero_norm'
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop radius] with x hx
    exact hbound derivativeOrder hderivativeOrder x hx
  · have hexponent : 0 < rate + (derivativeOrder : ℝ) := by positivity
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hexponent).comp tendsto_norm_cocompact_atTop).const_mul constant

theorem TensorDecay.tendsto_zero {order : ℕ} {rate : ℝ} {field : TensorField}
    (hdecay : TensorDecay order rate field) (hrate : 0 < rate) :
    Tendsto field (cocompact SpatialPoint) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (hdecay.iteratedFDeriv_tendsto_zero (Nat.zero_le order) hrate).norm
  simpa only [norm_iteratedFDeriv_zero, norm_zero] using h

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem metricInCoordinates_tendsto_one (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (endChart.metricInCoordinates data) (cocompact SpatialPoint) (𝓝 1) := by
  obtain ⟨rate, hrate, hmetric, _⟩ := hdecay
  have hpositive : 0 < rate := lt_trans (by norm_num) hrate
  have h := (hmetric.tendsto_zero hpositive).add_const (1 : CovariantTensor)
  simpa only [sub_add_cancel, zero_add] using h

theorem tensorInCoordinates_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (endChart.tensorInCoordinates data) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨rate, hrate, _, htensor⟩ := hdecay
  exact htensor.tendsto_zero (by linarith)

theorem inverseMetric_tendsto_one (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (fun x => (endChart.metricInCoordinates data x)⁻¹)
      (cocompact SpatialPoint) (𝓝 1) := by
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1 : CovariantTensor).det) := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [Matrix.det_one, heq]
    exact continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num)
  have h := (continuousAt_matrix_inv (1 : CovariantTensor) hscalar).tendsto.comp
    (endChart.metricInCoordinates_tendsto_one data hdecay)
  simpa only [Function.comp_def, inv_one] using h

theorem metricDet_tendsto_one (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (fun x => (endChart.metricInCoordinates data x).det)
      (cocompact SpatialPoint) (𝓝 1) := by
  have h := (continuous_id.matrix_det.tendsto (1 : CovariantTensor)).comp
    (endChart.metricInCoordinates_tendsto_one data hdecay)
  simpa only [Function.comp_def, id_eq, Matrix.det_one] using h

theorem volumeDensity_tendsto_one (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (endChart.volumeDensity data) (cocompact SpatialPoint) (𝓝 1) := by
  have h := (Real.continuous_sqrt.tendsto 1).comp (endChart.metricDet_tendsto_one data hdecay)
  change Tendsto (fun x => Real.sqrt (endChart.metricInCoordinates data x).det)
    (cocompact SpatialPoint) (𝓝 1)
  simpa only [Function.comp_def, Real.sqrt_one] using h

theorem exists_radius_volumeDensity_bounds (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ radius > (0 : ℝ), ∀ x : SpatialPoint, radius < ‖x‖ →
      (1 / 2 : ℝ) ≤ endChart.volumeDensity data x ∧ endChart.volumeDensity data x ≤ 2 := by
  have hlimit := endChart.volumeDensity_tendsto_one data hdecay
  have heventually : ∀ᶠ x in cocompact SpatialPoint,
      (1 / 2 : ℝ) < endChart.volumeDensity data x ∧ endChart.volumeDensity data x < 2 :=
    hlimit.eventually (Ioo_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨K, hK, hproperty⟩ := mem_cocompact.mp heventually
  obtain ⟨radius, hradius, hbound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨radius, hradius, ?_⟩
  intro x hx
  have hxK : x ∉ K := fun h => (not_le_of_gt hx) (hbound x h)
  exact ⟨(hproperty hxK).1.le, (hproperty hxK).2.le⟩

end AsymptoticEnd

end

end JSPPenrose
