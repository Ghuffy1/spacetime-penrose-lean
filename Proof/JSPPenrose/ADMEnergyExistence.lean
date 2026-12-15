module

public import JSPPenrose.WeakRadialDerivative

/-!
Existence of the actual ADM energy limit from the stated asymptotic decay and
integrable constraints, using the radial curvature-flux identity.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

theorem deriv_coordinateFlux_eq_coordinateDivergence
    {field : SpatialPoint → CartesianPoint} {radius : ℝ} (hradius : 0 < radius)
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x) :
    ∀ r : ℝ, radius < r →
      deriv (fun s => coordinateSphereIntegral s (radialContraction field)) r =
        coordinateSphereIntegral r (spatialDivergence field) :=
  deriv_eq_of_radial_weak_identity hradius.le
    (contDiffOn_coordinateFlux hradius.le hfield)
    (contDiffOn_coordinateDivergence hradius.le hfield)
    (fun _ htest hcompact hsupport =>
      integral_radial_flux_identity hradius htest hcompact hsupport hfield)

theorem integrableOn_coordinateSphereIntegral_exterior {integrand : SpatialPoint → ℝ}
    {radius : ℝ} (hradius : 0 ≤ radius)
    (hintegrable : IntegrableOn integrand {x : SpatialPoint | radius < ‖x‖}) :
    IntegrableOn (fun r => coordinateSphereIntegral r integrand) (Ioi radius) := by
  let exterior : Set SpatialPoint := {x | radius < ‖x‖}
  have hmeasurable : MeasurableSet exterior :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hindicator : Integrable (exterior.indicator integrand) (volume : Measure SpatialPoint) :=
    (integrable_indicator_iff hmeasurable).mpr hintegrable
  have hpolar := (integrable_coordinateSphereIntegral hindicator).mono_set
    (Ioi_subset_Ioi hradius)
  apply hpolar.congr
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro r hr
  dsimp only
  unfold coordinateSphereIntegral
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro direction
  have hx : r • (direction : SpatialPoint) ∈ exterior := by
    change radius < ‖r • (direction : SpatialPoint)‖
    rw [norm_coordinateSpherePoint (hradius.trans hr.le)]
    exact hr
  exact indicator_of_mem hx integrand

theorem hasDerivAt_coordinateFlux {field : SpatialPoint → CartesianPoint} {radius r : ℝ}
    (hradius : 0 < radius)
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x)
    (hr : radius < r) :
    HasDerivAt (fun s => coordinateSphereIntegral s (radialContraction field))
      (coordinateSphereIntegral r (spatialDivergence field)) r := by
  have hflux := contDiffOn_coordinateFlux hradius.le hfield
  rw [← deriv_coordinateFlux_eq_coordinateDivergence hradius hfield r hr]
  exact ((hflux.differentiableOn (by simp) r hr).differentiableAt
    (isOpen_Ioi.mem_nhds hr)).hasDerivAt

theorem coordinateFlux_sub_eq_intervalIntegral_divergence
    {field : SpatialPoint → CartesianPoint} {radius lower upper : ℝ}
    (hradius : 0 < radius)
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x)
    (hlower : radius < lower) (horder : lower ≤ upper) :
    coordinateSphereIntegral upper (radialContraction field) -
        coordinateSphereIntegral lower (radialContraction field) =
      ∫ r in lower..upper, coordinateSphereIntegral r (spatialDivergence field) := by
  have hsubset : uIcc lower upper ⊆ Ioi radius := by
    rw [uIcc_of_le horder]
    intro r hr
    exact hlower.trans_le hr.1
  have hcont := (contDiffOn_coordinateDivergence hradius.le hfield).continuousOn.mono hsubset
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hasDerivAt_coordinateFlux hradius hfield (hsubset hr)) hcont.intervalIntegrable).symm

theorem exists_coordinateFlux_limit {field : SpatialPoint → CartesianPoint} {radius : ℝ}
    (hradius : 0 < radius)
    (hfield : ∀ x : SpatialPoint, radius < ‖x‖ → ContDiffAt ℝ ∞ field x)
    (hdivergence : IntegrableOn (spatialDivergence field)
      {x : SpatialPoint | radius < ‖x‖}) :
    ∃ value : ℝ, Tendsto (fun r => coordinateSphereIntegral r (radialContraction field))
      atTop (𝓝 value) := by
  exact ⟨_, tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (fun _ hr => hasDerivAt_coordinateFlux hradius hfield hr)
    (integrableOn_coordinateSphereIntegral_exterior hradius.le hdivergence)⟩

namespace AsymptoticEnd

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_admEnergy_limit (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hconstraints : data.HasIntegrableConstraints) :
    ∃ energy : ℝ, Tendsto (admEnergyFlux (endChart.metricInCoordinates data)) atTop (𝓝 energy) := by
  obtain ⟨radius, hradius, hrend, hdivergence⟩ :=
    endChart.exists_radius_spatialDivergence_curvatureFlux_integrable data hdecay hconstraints
  have hfield (x : SpatialPoint) (hx : radius < ‖x‖) :
      ContDiffAt ℝ ∞ (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y) x := by
    apply endChart.scalarCurvatureFluxVector_contDiffAt data
    rw [endChart.chart_target]
    exact hrend.trans_lt hx
  obtain ⟨value, hvalue⟩ := exists_coordinateFlux_limit hradius hfield hdivergence
  refine ⟨value / (16 * Real.pi), ?_⟩
  apply (endChart.admEnergyFlux_tendsto_iff_curvatureEnergyFlux data hdecay _).mpr
  change Tendsto (fun r => coordinateSphereIntegral r
    (radialContraction (fun y => scalarCurvatureFluxVector (endChart.metricInCoordinates data) y)) /
      (16 * Real.pi)) atTop (𝓝 (value / (16 * Real.pi)))
  exact hvalue.div_const (16 * Real.pi)

end AsymptoticEnd

end

end JSPPenrose
