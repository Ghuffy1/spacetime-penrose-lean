module

public import JSPPenrose.MomentumDecay

/-!
Existence of the actual ADM momentum limits from asymptotic decay and the
integrable momentum constraint, completing existence of the ADM charges.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem exists_radius_momentumFlux_divergence_integrable (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧ ∀ i : SpatialIndex,
      IntegrableOn (spatialDivergence (momentumFluxVector (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) i))
        {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) := by
  obtain ⟨r₁, hr₁, hrend, hmomentum⟩ :=
    endChart.exists_radius_momentumDensity_integrable data hdecay hconstraints
  obtain ⟨r₂, _, _, hremainder⟩ :=
    endChart.exists_radius_momentumFluxRemainder_integrable data hdecay
  let radius := max r₁ r₂
  have hr₁R : r₁ ≤ radius := le_max_left _ _
  have hr₂R : r₂ ≤ radius := le_max_right _ _
  refine ⟨radius, hr₁.trans_le hr₁R, hrend.trans hr₁R, ?_⟩
  intro i
  have hJ : IntegrableOn (fun x => momentumDensity (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x i)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    (hmomentum i).mono_set (fun x hx => hr₁R.trans_lt hx)
  have hQ : IntegrableOn (fun x => momentumFluxRemainder (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) x i)
      {x : SpatialPoint | radius < ‖x‖} (volume : Measure SpatialPoint) :=
    (hremainder i).mono_set (fun x hx => hr₂R.trans_lt hx)
  apply (hJ.add hQ).congr
  apply ae_restrict_of_forall_mem (isOpen_lt continuous_const continuous_norm).measurableSet
  intro x hx
  have htarget : x ∈ endChart.chart.target := by
    rw [endChart.chart_target]
    exact (hrend.trans hr₁R).trans_lt hx
  exact (spatialDivergence_momentumFlux_eq_constraint_add_remainder
    (endChart.metricInCoordinates_contDiffAt data htarget)
    (endChart.tensorInCoordinates_contDiffAt data htarget)
    (endChart.metricInCoordinates_posDef data htarget).det_pos.ne' i).symm

theorem exists_admMomentum_component_limit (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) (i : SpatialIndex) :
    ∃ momentum : ℝ, Tendsto
      (admMomentumFlux (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) i)
      atTop (𝓝 momentum) := by
  obtain ⟨radius, hradius, hrend, hdivergence⟩ :=
    endChart.exists_radius_momentumFlux_divergence_integrable data hdecay hconstraints
  have hfield (x : SpatialPoint) (hx : radius < ‖x‖) :
      ContDiffAt ℝ ∞ (momentumFluxVector (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) i) x := by
    have htarget : x ∈ endChart.chart.target := by
      rw [endChart.chart_target]
      exact hrend.trans_lt hx
    exact contDiffAt_momentumFluxVector (endChart.metricInCoordinates_contDiffAt data htarget)
      (endChart.tensorInCoordinates_contDiffAt data htarget)
      (endChart.metricInCoordinates_posDef data htarget).det_pos.ne' i
  obtain ⟨value, hvalue⟩ := exists_coordinateFlux_limit hradius hfield (hdivergence i)
  have hintegrand : momentumFluxIntegrand (endChart.metricInCoordinates data)
      (endChart.tensorInCoordinates data) i =
      radialContraction (momentumFluxVector (endChart.metricInCoordinates data)
        (endChart.tensorInCoordinates data) i) := by
    funext x
    exact momentumFluxIntegrand_eq_radialContraction
      (endChart.metricInCoordinates_symmetric data x) (endChart.tensorInCoordinates_symmetric data x) i
  refine ⟨value / (8 * Real.pi), ?_⟩
  change Tendsto (fun r => coordinateSphereIntegral r
    (momentumFluxIntegrand (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) i) /
      (8 * Real.pi)) atTop (𝓝 (value / (8 * Real.pi)))
  rw [hintegrand]
  exact hvalue.div_const (8 * Real.pi)

theorem exists_admMomentum_limit (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hconstraints : data.HasIntegrableConstraints) :
    ∃ momentum : SpatialPoint, ∀ i : SpatialIndex, Tendsto
      (admMomentumFlux (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data) i)
      atTop (𝓝 (momentum i)) := by
  classical
  have hcomponent := fun i => endChart.exists_admMomentum_component_limit data hdecay hconstraints i
  choose value hvalue using hcomponent
  exact ⟨WithLp.toLp 2 value, hvalue⟩

theorem nonempty_admCharges (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hconstraints : data.HasIntegrableConstraints) :
    Nonempty (ADMCharges (endChart.metricInCoordinates data) (endChart.tensorInCoordinates data)) := by
  obtain ⟨energy, henergy⟩ := endChart.exists_admEnergy_limit data hdecay hconstraints
  obtain ⟨momentum, hmomentum⟩ := endChart.exists_admMomentum_limit data hdecay hconstraints
  exact ⟨{
    energy := energy
    momentum := momentum
    energy_limit := henergy
    momentum_limit := hmomentum
  }⟩

end

end JSPPenrose.AsymptoticEnd
