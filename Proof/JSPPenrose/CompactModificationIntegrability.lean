module

public import JSPPenrose.CompactModifiedEnd
public import JSPPenrose.ConformalConstraintIntegrability
public import JSPPenrose.CoordinateConstraintLocality
public import JSPPenrose.CoordinateScalarCurvature

/-!
An actual metric and tensor modification supported in a compact set preserves
integrability of the energy and momentum constraints. Equal coordinate fields
on the exterior tail give equal constraint densities and equal volume measures.
Smoothness supplies integrability on the compact complement.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

theorem constraint_densities_eq_of_coordinate_germs
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ endChart.chart.target)
    (hmetric : endChart.metricInCoordinates modified =ᶠ[𝓝 point]
      endChart.metricInCoordinates original)
    (htensor : endChart.tensorInCoordinates modified =ᶠ[𝓝 point]
      endChart.tensorInCoordinates original) :
    modified.intrinsicEnergyDensity (endChart.chart.symm point) =
        original.intrinsicEnergyDensity (endChart.chart.symm point) ∧
      modified.intrinsicMomentumNorm (endChart.chart.symm point) =
        original.intrinsicMomentumNorm (endChart.chart.symm point) := by
  constructor
  · calc
      _ = energyDensity (endChart.metricInCoordinates modified)
          (endChart.tensorInCoordinates modified) point :=
        endChart.intrinsicEnergyDensity_eq_coordinates modified hpoint
      _ = energyDensity (endChart.metricInCoordinates original)
          (endChart.tensorInCoordinates original) point := energyDensity_congr hmetric htensor
      _ = _ := (endChart.intrinsicEnergyDensity_eq_coordinates original hpoint).symm
  · change Real.sqrt (modified.intrinsicMomentumNormSq (endChart.chart.symm point)) =
      Real.sqrt (original.intrinsicMomentumNormSq (endChart.chart.symm point))
    rw [endChart.intrinsicMomentumNormSq_eq_coordinates modified hpoint,
      endChart.intrinsicMomentumNormSq_eq_coordinates original hpoint,
      momentumNormSq_congr hmetric htensor]

theorem coordinateVolume_restrict_eq_of_metric_eq
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (htarget : region ⊆ endChart.chart.target)
    (hmetric : ∀ point ∈ region,
      endChart.metricInCoordinates modified point = endChart.metricInCoordinates original point) :
    (endChart.coordinateVolume modified).restrict region =
      (endChart.coordinateVolume original).restrict region := by
  have hmeasure (data : SmoothInitialData M) :
      (endChart.coordinateVolume data).restrict region =
        ((volume : Measure SpatialPoint).withDensity
          (fun point => ENNReal.ofReal (endChart.volumeDensity data point))).restrict region := by
    rw [endChart.coordinateVolume_eq data, Measure.restrict_restrict_of_subset htarget]
  rw [hmeasure modified, hmeasure original, restrict_withDensity hregion,
    restrict_withDensity hregion]
  apply withDensity_congr_ae
  apply ae_restrict_of_forall_mem hregion
  intro point hpoint
  change ENNReal.ofReal (Real.sqrt (endChart.metricInCoordinates modified point).det) =
    ENNReal.ofReal (Real.sqrt (endChart.metricInCoordinates original point).det)
  rw [hmetric point hpoint]

variable [ConnectedSpace M]

theorem hasIntegrableConstraints_of_coordinate_tail_eq
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay original)
    (hcore : endChart.compactSet.Nonempty)
    (hconstraints : original.HasIntegrableConstraints) (radius : ℝ)
    (hfields : ∀ point : SpatialPoint, radius < ‖point‖ →
      endChart.metricInCoordinates modified point = endChart.metricInCoordinates original point ∧
        endChart.tensorInCoordinates modified point = endChart.tensorInCoordinates original point) :
    modified.HasIntegrableConstraints := by
  let outerRadius := max radius endChart.radius
  let region := {point : SpatialPoint | outerRadius < ‖point‖}
  have hopen : IsOpen region := isOpen_lt continuous_const continuous_norm
  have hregion : MeasurableSet region := hopen.measurableSet
  have htail {point : SpatialPoint} (hpoint : point ∈ region) : radius < ‖point‖ :=
    (le_max_left _ _).trans_lt hpoint
  have htarget : region ⊆ endChart.chart.target := by
    intro point hpoint
    rw [endChart.chart_target]
    change max radius endChart.radius < ‖point‖ at hpoint
    exact (le_max_right _ _).trans_lt hpoint
  have hmeasures := endChart.coordinateVolume_restrict_eq_of_metric_eq original modified
    hregion htarget (fun point hpoint => (hfields point (htail hpoint)).1)
  have hdensities (point : SpatialPoint) (hpoint : point ∈ region) :
      modified.intrinsicEnergyDensity (endChart.chart.symm point) =
          original.intrinsicEnergyDensity (endChart.chart.symm point) ∧
        modified.intrinsicMomentumNorm (endChart.chart.symm point) =
          original.intrinsicMomentumNorm (endChart.chart.symm point) := by
    apply endChart.constraint_densities_eq_of_coordinate_germs original modified (htarget hpoint)
    · exact coordinate_tail_germ radius (fun other hother => (hfields other hother).1) (htail hpoint)
    · exact coordinate_tail_germ radius (fun other hother => (hfields other hother).2) (htail hpoint)
  have hcompact : IsCompact (endChart.outerTail outerRadius)ᶜ :=
    endChart.isCompact_compl_outerTail original hdecay hcore (le_max_right _ _)
  have htransfer (oldFunction newFunction : M → ℝ) (hold : Continuous oldFunction)
      (hnew : Continuous newFunction)
      (hequal : ∀ point ∈ region,
        newFunction (endChart.chart.symm point) = oldFunction (endChart.chart.symm point))
      (hintegrable : Integrable oldFunction original.volume) :
      Integrable newFunction modified.volume := by
    have holdCoordinate : IntegrableOn (oldFunction ∘ endChart.chart.symm) region
        (endChart.coordinateVolume original) :=
      (endChart.integrableOn_inverseChart_iff original hopen htarget oldFunction hold).mpr
        hintegrable.integrableOn
    have hnewCoordinate : IntegrableOn (newFunction ∘ endChart.chart.symm) region
        (endChart.coordinateVolume modified) := by
      change Integrable (newFunction ∘ endChart.chart.symm)
        ((endChart.coordinateVolume modified).restrict region)
      rw [hmeasures]
      apply Integrable.congr holdCoordinate
      apply ae_restrict_of_forall_mem hregion
      intro point hpoint
      exact (hequal point hpoint).symm
    have hnewTail : IntegrableOn newFunction (endChart.outerTail outerRadius) modified.volume :=
      (endChart.integrableOn_inverseChart_iff modified hopen htarget newFunction hnew).mp hnewCoordinate
    apply (modified.continuous_integrable_iff_compl_compact hnew hcompact).mpr
    simpa only [compl_compl] using hnewTail
  constructor
  · exact htransfer original.intrinsicEnergyDensity modified.intrinsicEnergyDensity
      original.intrinsicEnergyDensity_smooth.continuous modified.intrinsicEnergyDensity_smooth.continuous
      (fun point hpoint => (hdensities point hpoint).1) hconstraints.1
  · exact htransfer original.intrinsicMomentumNorm modified.intrinsicMomentumNorm
      original.intrinsicMomentumNorm_continuous modified.intrinsicMomentumNorm_continuous
      (fun point hpoint => (hdensities point hpoint).2) hconstraints.2

theorem hasIntegrableConstraints_of_eq_off_compact
    (endChart : AsymptoticEnd M) (original modified : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay original)
    (hcore : endChart.compactSet.Nonempty) (hconstraints : original.HasIntegrableConstraints)
    {compactSet : Set M} (hcompact : IsCompact compactSet)
    (hmetric : ∀ point ∉ compactSet, modified.metric.inner point = original.metric.inner point)
    (htensor : ∀ point ∉ compactSet,
      modified.secondFundamentalForm point = original.secondFundamentalForm point) :
    modified.HasIntegrableConstraints := by
  obtain ⟨radius, _hradius, hfields⟩ :=
    endChart.exists_coordinate_tail_eq_of_eq_off_compact original modified hdecay hcompact hmetric htensor
  exact endChart.hasIntegrableConstraints_of_coordinate_tail_eq original modified
    hdecay hcore hconstraints radius hfields

end

end JSPPenrose.AsymptoticEnd
