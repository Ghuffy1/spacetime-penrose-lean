module

public import JSPPenrose.EnergyFluxComparison

/-!
The scalar-curvature connection flux and the ADM energy flux have a difference
that tends to zero on expanding coordinate spheres.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

local instance : IsFiniteMeasure unitSphereArea := by
  unfold unitSphereArea
  infer_instance

def scalarCurvatureFluxIntegrand (metric : TensorField) (x : SpatialPoint) : ℝ :=
  ∑ i, scalarCurvatureFluxVector metric x i * (x i / ‖x‖)

def curvatureEnergyFlux (metric : TensorField) (radius : ℝ) : ℝ :=
  coordinateSphereIntegral radius (scalarCurvatureFluxIntegrand metric) / (16 * Real.pi)

theorem contDiffAt_scalarCurvatureFluxVector {metric : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (hdet : (metric x).det ≠ 0) (m : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => scalarCurvatureFluxVector metric y m) x := by
  have hinverse := contDiffAt_tensor_inverse hmetric hdet
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => (metric y)⁻¹ i j) x :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp x hinverse
  have hΓ (a i j : SpatialIndex) := contDiffAt_coordinateChristoffel hmetric hdet a i j
  unfold scalarCurvatureFluxVector
  exact (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (hentry i j).mul (hΓ m i j)).sub
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun a _ => (hentry i m).mul (hΓ a i a))

theorem contDiffAt_energyFluxVector {metric : TensorField} {x : SpatialPoint}
    (hmetric : ContDiffAt ℝ ∞ metric x) (m : SpatialIndex) :
    ContDiffAt ℝ ∞ (fun y => energyFluxVector metric y m) x := by
  have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun y => metric y i j) x :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp x hmetric
  have hpartial (i a b : SpatialIndex) :
      ContDiffAt ℝ ∞ (partialDerivative i (fun y => metric y a b)) x :=
    ((hentry a b).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold energyFluxVector
  exact ContDiffAt.sum fun j _ => (hpartial j m j).sub (hpartial m j j)

theorem norm_radialCoordinate_le {x : SpatialPoint} (hx : 0 < ‖x‖) (i : SpatialIndex) :
    ‖x i / ‖x‖‖ ≤ 1 := by
  rw [norm_div, norm_norm]
  exact (div_le_one hx).mpr (PiLp.norm_apply_le x i)

theorem continuousAt_radialContraction {field : SpatialPoint → SpatialIndex → ℝ}
    {x : SpatialPoint} (hfield : ∀ i, ContinuousAt (fun y => field y i) x) (hx : x ≠ 0) :
    ContinuousAt (fun y => ∑ i, field y i * (y i / ‖y‖)) x := by
  apply tendsto_finsetSum
  intro i _
  exact (hfield i).mul ((PiLp.continuous_apply 2 (fun _ : SpatialIndex => ℝ) i).continuousAt.div continuous_norm.continuousAt
    (norm_ne_zero_iff.mpr hx))

theorem norm_scalarCurvatureFluxIntegrand_sub_energyFluxIntegrand_le {metric : TensorField}
    {x : SpatialPoint} {bound : ℝ} (hx : 0 < ‖x‖)
    (hbound : ∀ i, ‖scalarCurvatureFluxVector metric x i - energyFluxVector metric x i‖ ≤ bound) :
    ‖scalarCurvatureFluxIntegrand metric x - energyFluxIntegrand metric x‖ ≤ 3 * bound := by
  rw [energyFluxIntegrand_eq_vector]
  unfold scalarCurvatureFluxIntegrand
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : SpatialIndex, bound := by
      apply norm_sum_le_of_le
      intro i _
      rw [← sub_mul, norm_mul]
      exact (mul_le_mul (hbound i) (norm_radialCoordinate_le hx i) (norm_nonneg _)
        ((norm_nonneg _).trans (hbound i))).trans_eq (mul_one _)
    _ = _ := by simp

theorem coordinateSphereIntegral_sub (radius : ℝ) (f g : SpatialPoint → ℝ)
    (hf : Integrable (fun direction : SpatialUnitSphere => f (radius • (direction : SpatialPoint))) unitSphereArea)
    (hg : Integrable (fun direction : SpatialUnitSphere => g (radius • (direction : SpatialPoint))) unitSphereArea) :
    coordinateSphereIntegral radius (fun x => f x - g x) =
      coordinateSphereIntegral radius f - coordinateSphereIntegral radius g := by
  unfold coordinateSphereIntegral
  rw [integral_sub hf hg]
  ring

theorem norm_coordinateSphereIntegral_le (radius : ℝ) (f : SpatialPoint → ℝ) {bound : ℝ}
    (hbound : ∀ direction : SpatialUnitSphere, ‖f (radius • (direction : SpatialPoint))‖ ≤ bound) :
    ‖coordinateSphereIntegral radius f‖ ≤ 4 * Real.pi * radius ^ 2 * bound := by
  unfold coordinateSphereIntegral
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg radius)]
  have h := norm_integral_le_of_norm_le_const (μ := unitSphereArea)
    (f := fun direction : SpatialUnitSphere => f (radius • (direction : SpatialPoint)))
    (Filter.Eventually.of_forall hbound)
  rw [unitSphereArea_total_real] at h
  calc
    _ ≤ radius ^ 2 * (bound * (4 * Real.pi)) := mul_le_mul_of_nonneg_left h (sq_nonneg radius)
    _ = _ := by ring

theorem integrable_on_coordinateSphere {f : SpatialPoint → ℝ} {innerRadius radius : ℝ}
    (hf : ContinuousOn f {x : SpatialPoint | innerRadius < ‖x‖})
    (hradius : 0 < radius) (hinner : innerRadius < radius) :
    Integrable (fun direction : SpatialUnitSphere => f (radius • (direction : SpatialPoint)))
      unitSphereArea := by
  have hcont : Continuous (fun direction : SpatialUnitSphere => f (radius • (direction : SpatialPoint))) := by
    change Continuous (f ∘ fun direction : SpatialUnitSphere => radius • (direction : SpatialPoint))
    apply hf.comp_continuous ((show Continuous (fun x : SpatialPoint => radius • x) from
      continuous_const_smul radius).comp continuous_subtype_val)
    intro direction
    have hnorm : ‖(direction : SpatialPoint)‖ = 1 := by simp
    change innerRadius < ‖radius • (direction : SpatialPoint)‖
    rw [norm_smul, Real.norm_of_nonneg hradius.le, hnorm, mul_one]
    exact hinner
  exact hcont.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem energyFluxIntegrand_continuousOn (endChart : AsymptoticEnd M) (data : SmoothInitialData M) :
    ContinuousOn (energyFluxIntegrand (endChart.metricInCoordinates data)) endChart.chart.target := by
  intro x hx
  have hnorm : 0 < ‖x‖ := endChart.radius_pos.trans (by simpa [endChart.chart_target] using hx)
  have hcont := continuousAt_radialContraction
    (fun i => (contDiffAt_energyFluxVector (endChart.metricInCoordinates_contDiffAt data hx) i).continuousAt)
    (norm_pos_iff.mp hnorm)
  have heq : energyFluxIntegrand (endChart.metricInCoordinates data) =
      fun y => ∑ i, energyFluxVector (endChart.metricInCoordinates data) y i * (y i / ‖y‖) := by
    funext y
    exact energyFluxIntegrand_eq_vector _ y
  rw [heq]
  exact hcont.continuousWithinAt

theorem scalarCurvatureFluxIntegrand_continuousOn (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) :
    ContinuousOn (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data)) endChart.chart.target := by
  intro x hx
  have hnorm : 0 < ‖x‖ := endChart.radius_pos.trans (by simpa [endChart.chart_target] using hx)
  exact (continuousAt_radialContraction
    (fun i => (contDiffAt_scalarCurvatureFluxVector (endChart.metricInCoordinates_contDiffAt data hx)
      (endChart.metricInCoordinates_posDef data hx).det_pos.ne' i).continuousAt)
    (norm_pos_iff.mp hnorm)).continuousWithinAt

theorem curvatureEnergyFlux_sub_admEnergyFlux_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    Tendsto (fun radius => curvatureEnergyFlux (endChart.metricInCoordinates data) radius -
      admEnergyFlux (endChart.metricInCoordinates data) radius) atTop (𝓝 0) := by
  obtain ⟨rate, hrate, constant, _, radius, hradius, hrend, hcomparison⟩ :=
    endChart.exists_energyFluxVector_comparison_decay data hdecay
  have hW : ContinuousOn (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data))
      {x : SpatialPoint | endChart.radius < ‖x‖} := by
    simpa only [endChart.chart_target] using endChart.scalarCurvatureFluxIntegrand_continuousOn data
  have hV : ContinuousOn (energyFluxIntegrand (endChart.metricInCoordinates data))
      {x : SpatialPoint | endChart.radius < ‖x‖} := by
    simpa only [endChart.chart_target] using endChart.energyFluxIntegrand_continuousOn data
  have hbound (r : ℝ) (hr : radius < r) :
      ‖coordinateSphereIntegral r (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data)) -
        coordinateSphereIntegral r (energyFluxIntegrand (endChart.metricInCoordinates data))‖ ≤
        (12 * Real.pi * constant) * r ^ (-(2 * rate - 1)) := by
    have hr0 : 0 < r := hradius.trans hr
    have hscale (direction : SpatialUnitSphere) : ‖r • (direction : SpatialPoint)‖ = r := by
      have hunit : ‖(direction : SpatialPoint)‖ = 1 := by simp
      rw [norm_smul, Real.norm_of_nonneg hr0.le, hunit, mul_one]
    have hpoint (direction : SpatialUnitSphere) :
        ‖scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data) (r • (direction : SpatialPoint)) -
          energyFluxIntegrand (endChart.metricInCoordinates data) (r • (direction : SpatialPoint))‖ ≤
            3 * (constant * r ^ (-(2 * rate + 1))) := by
      apply norm_scalarCurvatureFluxIntegrand_sub_energyFluxIntegrand_le
        (by simpa only [hscale] using hr0)
      intro i
      simpa only [hscale] using hcomparison (r • (direction : SpatialPoint))
        (by simpa only [hscale] using hr) i
    rw [← coordinateSphereIntegral_sub r _ _
      (integrable_on_coordinateSphere hW hr0 (hrend.trans_lt hr))
      (integrable_on_coordinateSphere hV hr0 (hrend.trans_lt hr))]
    calc
      _ ≤ 4 * Real.pi * r ^ 2 * (3 * (constant * r ^ (-(2 * rate + 1)))) :=
        norm_coordinateSphereIntegral_le r _ hpoint
      _ = (12 * Real.pi * constant) * (r ^ 2 * r ^ (-(2 * rate + 1))) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr0]
        congr 2
        ring
  have hraw : Tendsto (fun r =>
      coordinateSphereIntegral r (scalarCurvatureFluxIntegrand (endChart.metricInCoordinates data)) -
        coordinateSphereIntegral r (energyFluxIntegrand (endChart.metricInCoordinates data)))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm'
    · filter_upwards [eventually_gt_atTop radius] with r hr
      exact hbound r hr
    · simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (show 0 < 2 * rate - 1 by linarith)).const_mul (12 * Real.pi * constant)
  simpa only [curvatureEnergyFlux, admEnergyFlux, sub_div, zero_div] using
    hraw.div_const (16 * Real.pi)

theorem admEnergyFlux_tendsto_iff_curvatureEnergyFlux (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) (energy : ℝ) :
    Tendsto (admEnergyFlux (endChart.metricInCoordinates data)) atTop (𝓝 energy) ↔
      Tendsto (curvatureEnergyFlux (endChart.metricInCoordinates data)) atTop (𝓝 energy) := by
  have hdiff := endChart.curvatureEnergyFlux_sub_admEnergyFlux_tendsto_zero data hdecay
  constructor
  · intro h
    have hsum := hdiff.add h
    simpa only [sub_add_cancel, zero_add] using hsum
  · intro h
    have hsub := h.sub hdiff
    have heq : (fun r => curvatureEnergyFlux (endChart.metricInCoordinates data) r -
        (curvatureEnergyFlux (endChart.metricInCoordinates data) r -
          admEnergyFlux (endChart.metricInCoordinates data) r)) =
        admEnergyFlux (endChart.metricInCoordinates data) := by
      funext r
      ring
    rw [heq, sub_zero] at hsub
    exact hsub

end AsymptoticEnd

end

end JSPPenrose
