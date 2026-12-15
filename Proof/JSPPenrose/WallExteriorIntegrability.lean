module

public import JSPPenrose.WallExteriorConstraints
public import JSPPenrose.ConformalConstraintIntegrability

/-!
The lifted end has exactly the ambient coordinate volume. Its constraint
densities also agree, so ambient constraint integrability passes to the
actual retained manifold, including its compact boundary region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.WallExterior

noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set
open scoped Classical ContDiff ENNReal Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  (function : M → ℝ)
  (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
  (hinterior : Side function)
  (hregular : ∀ point, function point = 0 → mvfderiv (I := 𝓡∂ 3) function point ≠ 0)

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace (Retained function) := borel (Retained function)
local instance : BorelSpace (Retained function) := ⟨rfl⟩

theorem liftedEnd_coordinateVolume_eq (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0}) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    let actual := restrictedData function hsmooth hinterior hregular data hcompact
    let retainedEnd := liftedEnd function hsmooth hinterior hregular base endChart hpositive
    retainedEnd.coordinateVolume actual = endChart.coordinateVolume data := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let retainedEnd := liftedEnd function hsmooth hinterior hregular base endChart hpositive
  change retainedEnd.coordinateVolume actual = endChart.coordinateVolume data
  rw [retainedEnd.coordinateVolume_eq actual, endChart.coordinateVolume_eq data]
  change ((volume : Measure SpatialPoint).withDensity
      (fun point => ENNReal.ofReal (retainedEnd.volumeDensity actual point))).restrict endChart.chart.target = _
  rw [restrict_withDensity endChart.chart.open_target.measurableSet,
    restrict_withDensity endChart.chart.open_target.measurableSet]
  apply withDensity_congr_ae
  apply ae_restrict_of_forall_mem endChart.chart.open_target.measurableSet
  intro point hpoint
  have hnorm : endChart.radius < ‖point‖ := by
    rwa [endChart.chart_target] at hpoint
  have hfields := liftedEnd_coordinate_fields function hsmooth hinterior hregular
    base endChart hpositive data hcompact hnorm
  unfold AsymptoticEnd.volumeDensity
  change ENNReal.ofReal (Real.sqrt (Matrix.det (retainedEnd.metricInCoordinates actual point))) =
    ENNReal.ofReal (Real.sqrt (Matrix.det (endChart.metricInCoordinates data point)))
  rw [hfields.1]

theorem liftedEnd_hasIntegrableConstraints (base : Retained function) (endChart : AsymptoticEnd M)
    (hpositive : ∀ point ∈ endChart.chart.source, 0 < function point)
    (data : SmoothInitialData M) (hcompact : IsCompact {point : M | function point = 0})
    (hconstraints : data.HasIntegrableConstraints) :
    letI := chartedSpace function hsmooth hinterior hregular
    letI := isManifold function hsmooth hinterior hregular
    (restrictedData function hsmooth hinterior hregular data hcompact).HasIntegrableConstraints := by
  letI := chartedSpace function hsmooth hinterior hregular
  letI := isManifold function hsmooth hinterior hregular
  let actual := restrictedData function hsmooth hinterior hregular data hcompact
  let retainedEnd := liftedEnd function hsmooth hinterior hregular base endChart hpositive
  have hmeasure := liftedEnd_coordinateVolume_eq function hsmooth hinterior hregular
    base endChart hpositive data hcompact
  have htransfer (oldFunction : M → ℝ) (newFunction : Retained function → ℝ)
      (hold : Continuous oldFunction) (hnew : Continuous newFunction)
      (hequal : ∀ point ∈ endChart.chart.target,
        newFunction (retainedEnd.chart.symm point) = oldFunction (endChart.chart.symm point))
      (hintegrable : IntegrableOn oldFunction endChart.chart.source data.volume) :
      IntegrableOn newFunction retainedEnd.chart.source actual.volume := by
    have holdCoordinates : IntegrableOn (oldFunction ∘ endChart.chart.symm)
        endChart.chart.target (endChart.coordinateVolume data) := by
      apply (endChart.integrableOn_inverseChart_iff data endChart.chart.open_target Subset.rfl
        oldFunction hold).mpr
      simpa only [endChart.chart.symm_image_target_eq_source] using hintegrable
    have hnewCoordinates : IntegrableOn (newFunction ∘ retainedEnd.chart.symm)
        retainedEnd.chart.target (retainedEnd.coordinateVolume actual) := by
      change Integrable (newFunction ∘ retainedEnd.chart.symm)
        ((retainedEnd.coordinateVolume actual).restrict endChart.chart.target)
      rw [hmeasure]
      apply Integrable.congr holdCoordinates
      apply ae_restrict_of_forall_mem endChart.chart.open_target.measurableSet
      intro point hpoint
      exact (hequal point hpoint).symm
    have h := (retainedEnd.integrableOn_inverseChart_iff actual retainedEnd.chart.open_target
      Subset.rfl newFunction hnew).mp hnewCoordinates
    simpa only [retainedEnd.chart.symm_image_target_eq_source] using h
  have hdensities (point : SpatialPoint) (hpoint : point ∈ endChart.chart.target) :
      actual.intrinsicEnergyDensity (retainedEnd.chart.symm point) =
          data.intrinsicEnergyDensity (endChart.chart.symm point) ∧
        actual.intrinsicMomentumNorm (retainedEnd.chart.symm point) =
          data.intrinsicMomentumNorm (endChart.chart.symm point) := by
    have h := constraint_densities_pullback function hsmooth hinterior hregular
      data hcompact (retainedEnd.chart.symm point)
    have hvalue : (retainedEnd.chart.symm point).val = endChart.chart.symm point :=
      liftedEndInverse_val function base endChart hpositive hpoint
    rw [hvalue] at h
    exact ⟨h.1, congrArg Real.sqrt h.2⟩
  obtain ⟨henergy, hmomentum⟩ := (data.hasIntegrableConstraints_iff_on_end endChart).mp hconstraints
  apply (actual.hasIntegrableConstraints_iff_on_end retainedEnd).mpr
  exact ⟨htransfer data.intrinsicEnergyDensity actual.intrinsicEnergyDensity
      data.intrinsicEnergyDensity_smooth.continuous actual.intrinsicEnergyDensity_smooth.continuous
      (fun point hpoint => (hdensities point hpoint).1) henergy,
    htransfer data.intrinsicMomentumNorm actual.intrinsicMomentumNorm
      data.intrinsicMomentumNorm_continuous actual.intrinsicMomentumNorm_continuous
      (fun point hpoint => (hdensities point hpoint).2) hmomentum⟩

end

end JSPPenrose.WallExterior
