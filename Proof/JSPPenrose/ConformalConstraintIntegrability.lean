module

public import JSPPenrose.ScalarEquationCoefficients
public import JSPPenrose.EndCompactification
public import JSPPenrose.DecayContractions

/-!
The affine conformal family produced by the regularized scalar equation
retains globally integrable constraints. The proof uses the existing
coordinate-volume comparison on the end and compactness of its complement.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance conformalConstraintMeasurableSpace : MeasurableSpace M := borel M
local instance conformalConstraintBorelSpace : BorelSpace M := ⟨rfl⟩

namespace AsymptoticEnd

theorem integrableOn_inverseChart_iff (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) {region : Set SpatialPoint}
    (hregionOpen : IsOpen region) (htarget : region ⊆ endChart.chart.target)
    (function : M → ℝ) (hfunction : Continuous function) :
    IntegrableOn (function ∘ endChart.chart.symm) region (endChart.coordinateVolume data) ↔
      IntegrableOn function (endChart.chart.symm '' region) data.volume := by
  have hregion : MeasurableSet region := hregionOpen.measurableSet
  have hsource : endChart.chart.symm '' region ⊆ endChart.chart.source := by
    rintro _ ⟨coordinate, hcoordinate, rfl⟩
    exact endChart.chart.map_target (htarget hcoordinate)
  have hcoordinate : AEMeasurable endChart.chart
      (data.volume.restrict endChart.chart.source) :=
    endChart.chart.continuousOn.aemeasurable endChart.chart.open_source.measurableSet
  have hrestrictedCoordinate : AEMeasurable endChart.chart
      (data.volume.restrict (endChart.chart.symm '' region)) :=
    hcoordinate.mono_measure (Measure.restrict_mono_set data.volume hsource)
  have hmap : (endChart.coordinateVolume data).restrict region =
      Measure.map endChart.chart (data.volume.restrict (endChart.chart.symm '' region)) := by
    rw [coordinateVolume, Measure.restrict_map_of_aemeasurable hcoordinate hregion,
      Measure.restrict_restrict' endChart.chart.open_source.measurableSet,
      inter_comm, ← endChart.chart.symm_image_eq_source_inter_preimage htarget]
  have hpullback : AEStronglyMeasurable (function ∘ endChart.chart.symm)
      (Measure.map endChart.chart (data.volume.restrict (endChart.chart.symm '' region))) := by
    rw [← hmap]
    exact (hfunction.comp_continuousOn
      (endChart.chart.continuousOn_symm.mono htarget)).aestronglyMeasurable hregion
  have hroundTrip : (function ∘ endChart.chart.symm) ∘ endChart.chart =ᵐ[
      data.volume.restrict (endChart.chart.symm '' region)] function := by
    have himage : MeasurableSet (endChart.chart.symm '' region) :=
      (endChart.chart.isOpen_image_symm_of_subset_target hregionOpen htarget).measurableSet
    filter_upwards [ae_restrict_mem himage] with point hpoint
    simp only [Function.comp_apply, endChart.chart.left_inv (hsource hpoint)]
  change Integrable (function ∘ endChart.chart.symm)
    ((endChart.coordinateVolume data).restrict region) ↔ _
  rw [hmap, integrable_map_measure hpullback hrestrictedCoordinate]
  exact integrable_congr hroundTrip

theorem exists_radius_integrableOn_outerTail_iff (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data) :
    ∃ cutoff > (0 : ℝ), endChart.radius ≤ cutoff ∧
      ∀ radius, cutoff ≤ radius → ∀ function : M → ℝ, Continuous function →
        (IntegrableOn function (endChart.outerTail radius) data.volume ↔
          IntegrableOn (function ∘ endChart.chart.symm)
            {coordinate : SpatialPoint | radius < ‖coordinate‖} volume) := by
  obtain ⟨densityRadius, hdensityRadius, hdensity⟩ :=
    endChart.exists_radius_volumeDensity_bounds data hdecay
  let cutoff := max densityRadius endChart.radius
  refine ⟨cutoff, hdensityRadius.trans_le (le_max_left _ _), le_max_right _ _, ?_⟩
  intro radius hradius function hfunction
  let region := {coordinate : SpatialPoint | radius < ‖coordinate‖}
  have hregion : MeasurableSet region :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have htarget : region ⊆ endChart.chart.target := by
    intro coordinate hcoordinate
    rw [endChart.chart_target]
    exact ((le_max_right densityRadius endChart.radius).trans hradius).trans_lt hcoordinate
  have hmeasure : (endChart.coordinateVolume data).restrict region =
      ((volume : Measure SpatialPoint).withDensity
        (fun coordinate => ENNReal.ofReal (endChart.volumeDensity data coordinate))).restrict region := by
    rw [endChart.coordinateVolume_eq data, Measure.restrict_restrict_of_subset htarget]
  have hweighted : IntegrableOn (function ∘ endChart.chart.symm) region
      (endChart.coordinateVolume data) ↔
        IntegrableOn (function ∘ endChart.chart.symm) region volume := by
    change Integrable _ ((endChart.coordinateVolume data).restrict region) ↔ _
    rw [hmeasure]
    apply GeometricMeasure.integrable_withDensity_restrict_iff _ hregion
    intro coordinate hcoordinate
    have hbounds := hdensity coordinate
      (((le_max_left densityRadius endChart.radius).trans hradius).trans_lt hcoordinate)
    constructor
    · simpa using ENNReal.ofReal_le_ofReal hbounds.2
    · have hreal : (1 : ℝ) ≤ 2 * endChart.volumeDensity data coordinate := by linarith
      simpa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] using
        ENNReal.ofReal_le_ofReal hreal
  exact (endChart.integrableOn_inverseChart_iff data
    (isOpen_lt continuous_const continuous_norm) htarget function hfunction).symm.trans hweighted

end AsymptoticEnd

namespace SmoothInitialData

theorem conformalPerturbation_energyDensity_norm_le (data : SmoothInitialData M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hnonnegative : ∀ point, 0 ≤ function point) (parameter : ℝ)
    (hparameter : 0 ≤ parameter) (point : M) :
    ‖(data.conformalPerturbation function hsmooth hnonnegative parameter hparameter).intrinsicEnergyDensity point‖ ≤
      ‖data.intrinsicEnergyDensity point‖ + (4 * parameter) * ‖data.laplacian function point‖ := by
  let factor := 1 + parameter * function point
  have hfactor : 1 ≤ factor := affineConformalFactor_one_le function hnonnegative parameter hparameter point
  have hfactorPositive : 0 < factor := zero_lt_one.trans_le hfactor
  have hinverse : factor⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hfactor
  have hfourth : (factor ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hfactor)
  have hcorrection : ‖4 * factor⁻¹ * (parameter * data.laplacian function point)‖ ≤
      (4 * parameter) * ‖data.laplacian function point‖ := by
    rw [norm_mul, norm_mul, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
      Real.norm_of_nonneg (inv_nonneg.mpr hfactorPositive.le), Real.norm_of_nonneg hparameter]
    calc
      4 * factor⁻¹ * (parameter * ‖data.laplacian function point‖) =
          factor⁻¹ * ((4 * parameter) * ‖data.laplacian function point‖) := by ring
      _ ≤ 1 * ((4 * parameter) * ‖data.laplacian function point‖) :=
        mul_le_mul_of_nonneg_right hinverse (by positivity)
      _ = _ := one_mul _
  change ‖(data.conformal (fun other => 1 + parameter * function other)
    (affineConformalFactor_smooth function hsmooth parameter)
    (affineConformalFactor_pos function hnonnegative parameter hparameter)).intrinsicEnergyDensity point‖ ≤ _
  rw [data.conformal_intrinsicEnergyDensity _
    (affineConformalFactor_smooth function hsmooth parameter)
    (affineConformalFactor_pos function hnonnegative parameter hparameter) point,
    data.laplacian_affine function hsmooth 1 parameter point]
  change ‖(factor ^ 4)⁻¹ * (data.intrinsicEnergyDensity point -
    4 * factor⁻¹ * (parameter * data.laplacian function point))‖ ≤ _
  calc
    _ = (factor ^ 4)⁻¹ * ‖data.intrinsicEnergyDensity point -
        4 * factor⁻¹ * (parameter * data.laplacian function point)‖ := by
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hfactorPositive.le 4))]
    _ ≤ ‖data.intrinsicEnergyDensity point -
        4 * factor⁻¹ * (parameter * data.laplacian function point)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hfourth
    _ ≤ ‖data.intrinsicEnergyDensity point‖ +
        ‖4 * factor⁻¹ * (parameter * data.laplacian function point)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add_right hcorrection _

end SmoothInitialData

namespace ScalarEquationCoefficients

variable [ConnectedSpace M] {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem conformalPerturbation_hasIntegrableConstraints
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (hconstraints : data.HasIntegrableConstraints) (hdominant : data.SatisfiesDominantEnergyCondition)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (hsecond : DerivativeDecay 2 1 (function ∘ endChart.chart.symm))
    (hequation : ∀ point, data.laplacian function point + data.regularizedLaplacianSource
      function coefficients.drift coefficients.regularizer coefficients.forcing point = 0)
    (parameter : ℝ) (hparameter : 0 ≤ parameter) :
    (data.conformalPerturbation function hsmooth hnonnegative parameter hparameter).HasIntegrableConstraints := by
  let transformed := data.conformalPerturbation function hsmooth hnonnegative parameter hparameter
  have hnewDecay : endChart.HasRequiredDecay transformed :=
    endChart.hasRequiredDecay_conformalPerturbation data function hsmooth hnonnegative parameter
      hparameter hdecay 1 (by norm_num) hsecond
  have hnewDominant : transformed.SatisfiesDominantEnergyCondition := by
    apply data.conformalPerturbation_dominantEnergy function hsmooth hnonnegative parameter hparameter hdominant
    intro point
    exact (data.regularized_equation_strict_laplacian_bound function coefficients.drift
      coefficients.regularizer coefficients.forcing coefficients.drift_dominates
      coefficients.forcing_pos hequation point).le
  apply (transformed.hasIntegrableConstraints_iff_energy_of_dominantEnergy hnewDominant).mpr
  obtain ⟨oldCutoff, _holdPositive, holdEnd, holdTransfer⟩ :=
    endChart.exists_radius_integrableOn_outerTail_iff data hdecay
  obtain ⟨newCutoff, _hnewPositive, _hnewEnd, hnewTransfer⟩ :=
    endChart.exists_radius_integrableOn_outerTail_iff transformed hnewDecay
  obtain ⟨sourceRadius, _hsourcePositive, _hsourceEnd, hsource⟩ :=
    coefficients.source_integrable function hsmooth hdecay (hsecond.mono_order (by norm_num))
  let radius := max sourceRadius (max oldCutoff newCutoff)
  have hsourceRadius : sourceRadius ≤ radius := le_max_left _ _
  have holdRadius : oldCutoff ≤ radius := (le_max_left _ _).trans (le_max_right _ _)
  have hnewRadius : newCutoff ≤ radius := (le_max_right _ _).trans (le_max_right _ _)
  have hradiusEnd : endChart.radius ≤ radius := holdEnd.trans holdRadius
  let region := {coordinate : SpatialPoint | radius < ‖coordinate‖}
  have hregion : MeasurableSet region :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have holdEnergy : IntegrableOn (data.intrinsicEnergyDensity ∘ endChart.chart.symm) region volume :=
    (holdTransfer radius holdRadius data.intrinsicEnergyDensity
      data.intrinsicEnergyDensity_smooth.continuous).mp hconstraints.1.integrableOn
  have hlaplacian : IntegrableOn (data.laplacian function ∘ endChart.chart.symm) region volume := by
    apply (hsource.neg.mono_set (fun coordinate hcoordinate => hsourceRadius.trans_lt hcoordinate)).congr
    apply ae_restrict_of_forall_mem hregion
    intro coordinate _
    have h := hequation (endChart.chart.symm coordinate)
    change -data.regularizedLaplacianSource function coefficients.drift
      coefficients.regularizer coefficients.forcing (endChart.chart.symm coordinate) =
        data.laplacian function (endChart.chart.symm coordinate)
    linarith
  have hnewContinuous : Continuous transformed.intrinsicEnergyDensity :=
    transformed.intrinsicEnergyDensity_smooth.continuous
  have htarget : region ⊆ endChart.chart.target := by
    intro coordinate hcoordinate
    rw [endChart.chart_target]
    exact hradiusEnd.trans_lt hcoordinate
  have hnewEnergy : IntegrableOn (transformed.intrinsicEnergyDensity ∘ endChart.chart.symm) region volume := by
    apply (holdEnergy.norm.add (hlaplacian.norm.const_mul (4 * parameter))).mono'
      ((hnewContinuous.comp_continuousOn
        (endChart.chart.continuousOn_symm.mono htarget)).aestronglyMeasurable hregion)
    apply ae_restrict_of_forall_mem hregion
    intro coordinate _
    exact data.conformalPerturbation_energyDensity_norm_le function hsmooth hnonnegative parameter
      hparameter (endChart.chart.symm coordinate)
  have hnewTail : IntegrableOn transformed.intrinsicEnergyDensity (endChart.outerTail radius)
      transformed.volume :=
    (hnewTransfer radius hnewRadius transformed.intrinsicEnergyDensity hnewContinuous).mpr hnewEnergy
  have hcompact : IsCompact (endChart.outerTail radius)ᶜ :=
    endChart.isCompact_compl_outerTail data hdecay hcore hradiusEnd
  apply (transformed.continuous_integrable_iff_compl_compact hnewContinuous hcompact).mpr
  simpa only [compl_compl] using hnewTail

end ScalarEquationCoefficients

end

end JSPPenrose
