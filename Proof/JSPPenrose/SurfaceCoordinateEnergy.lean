module

public import JSPPenrose.SurfaceLocalEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Integration of the concrete coordinate energy bound for a localized
smooth surface scalar, using the actual nonlinear area formula.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped BigOperators ContDiff ENNReal Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : MeasurableSpace S := borel S
local instance : BorelSpace S := ⟨rfl⟩

theorem energyDensity_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : smoothFunctions S) :
    Continuous (energyDensity surface data first second) :=
  (first.property.continuous.mul second.property.continuous).add
    (gradientPairing_continuous surface data first second)

theorem surfaceGradient_zero_of_notMem_tsupport (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : S → ℝ) {point : S}
    (hpoint : point ∉ tsupport function) : surface.surfaceGradient data function point = 0 := by
  apply (surface.surfaceGradient_eq_zero_iff data function point).mpr
  rw [EmbeddedSurface.surface_mvfderiv_eq_of_eventuallyEq
    (notMem_tsupport_iff_eventuallyEq.mp hpoint)]
  exact mvfderiv_const (0 : ℝ)

theorem localizedEnergy_zero_outside (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (cutoff function : smoothFunctions S) {point : S}
    (hpoint : point ∉ tsupport (cutoff : S → ℝ)) :
    energyDensity surface data (localizedFunction cutoff function) (localizedFunction cutoff function) point = 0 := by
  have houtside : point ∉ tsupport (localizedFunction cutoff function : S → ℝ) :=
    fun h => hpoint (tsupport_mul_subset_left h)
  have hzero := image_eq_zero_of_notMem_tsupport houtside
  have hgradient := surfaceGradient_zero_of_notMem_tsupport surface data
    (localizedFunction cutoff function) houtside
  simp only [energyDensity, gradientPairing, hzero, hgradient, zero_mul, map_zero,
    ContinuousLinearMap.zero_apply, add_zero]

theorem coordinateEnergy_continuous (function : SurfacePoint → ℝ)
    (hfunction : ContDiff ℝ ∞ function) : Continuous (coordinateEnergyDensity function) :=
  (hfunction.continuous.pow 2).add ((hfunction.continuous_fderiv (by simp)).norm.pow 2)

theorem coordinateEnergy_integrable (function : SurfacePoint → ℝ)
    (hfunction : ContDiff ℝ ∞ function) (hcompact : HasCompactSupport function) :
    Integrable (coordinateEnergyDensity function) (volume : Measure SurfacePoint) := by
  have hvalueSupport : HasCompactSupport (fun point => function point ^ 2) := by
    apply HasCompactSupport.intro hcompact.isCompact
    intro point hpoint
    rw [image_eq_zero_of_notMem_tsupport hpoint, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hderivativeSupport : HasCompactSupport (fun point => ‖fderiv ℝ function point‖) :=
    (hcompact.fderiv (𝕜 := ℝ)).norm
  have hderivativeSquareSupport : HasCompactSupport (fun point => ‖fderiv ℝ function point‖ ^ 2) := by
    apply HasCompactSupport.intro hderivativeSupport.isCompact
    intro point hpoint
    rw [image_eq_zero_of_notMem_tsupport hpoint, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hsupport : HasCompactSupport (coordinateEnergyDensity function) :=
    hvalueSupport.add hderivativeSquareSupport
  exact (coordinateEnergy_continuous function hfunction).integrable_of_hasCompactSupport hsupport

theorem exists_local_coordinateEnergy_integral_bound (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (cutoff : smoothFunctions S)
    (hsource : tsupport (cutoff : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ function : smoothFunctions S,
      (∫ coordinate, coordinateEnergyDensity
        (EmbeddedSurface.surfaceCoordinateTest center (localizedFunction cutoff function)) coordinate) ≤
          bound * energyPairing surface data function function := by
  let compact := (extChartAt (𝓡 2) center) '' tsupport (cutoff : S → ℝ)
  have hcompact : IsCompact compact :=
    (HasCompactSupport.of_compactSpace (cutoff : S → ℝ)).image_of_continuousOn
      ((continuousOn_extChartAt center).mono hsource)
  have htarget : compact ⊆ (extChartAt (𝓡 2) center).target := by
    rintro coordinate ⟨point, hpoint, rfl⟩
    exact (extChartAt (𝓡 2) center).map_source (hsource hpoint)
  obtain ⟨coordinateBound, hcoordinateBound, hbound⟩ :=
    exists_uniform_coordinateEnergy_bound surface data center compact hcompact htarget
  obtain ⟨localizationBound, hlocalizationBound, hlocalization⟩ :=
    exists_localization_energy_bound surface data cutoff
  refine ⟨coordinateBound * localizationBound, mul_nonneg hcoordinateBound hlocalizationBound, ?_⟩
  intro function
  let localized := localizedFunction cutoff function
  let coordinateFunction := EmbeddedSurface.surfaceCoordinateTest center localized
  have hlocalizedSource : tsupport (localized : S → ℝ) ⊆ (extChartAt (𝓡 2) center).source :=
    tsupport_mul_subset_left.trans hsource
  have hlocalizedCompact : HasCompactSupport (localized : S → ℝ) :=
    HasCompactSupport.of_compactSpace _
  have hcoordinateSmooth : ContDiff ℝ ∞ coordinateFunction :=
    EmbeddedSurface.surfaceCoordinateTest_contDiff center localized localized.property
      hlocalizedCompact hlocalizedSource
  have hcoordinateCompact : HasCompactSupport coordinateFunction :=
    EmbeddedSurface.surfaceCoordinateTest_hasCompactSupport center localized
      hlocalizedCompact hlocalizedSource
  have hsupportCoordinate : tsupport coordinateFunction ⊆ compact :=
    (EmbeddedSurface.surfaceCoordinateTest_tsupport_subset center localized
      hlocalizedCompact hlocalizedSource).trans (image_mono tsupport_mul_subset_left)
  have hcoordinateZero (coordinate : SurfacePoint) (houtside : coordinate ∉ compact) :
      coordinateEnergyDensity coordinateFunction coordinate = 0 := by
    have hnotSupport : coordinate ∉ tsupport coordinateFunction :=
      fun h => houtside (hsupportCoordinate h)
    simp only [coordinateEnergyDensity, image_eq_zero_of_notMem_tsupport hnotSupport,
      fderiv_of_notMem_tsupport ℝ hnotSupport, norm_zero, zero_pow two_ne_zero, add_zero]
  let weightedEnergy := fun coordinate => surface.chartAreaDensity data center coordinate *
    energyDensity surface data localized localized ((extChartAt (𝓡 2) center).symm coordinate)
  have hweightedContinuous : ContinuousOn weightedEnergy compact := by
    intro coordinate hcoordinate
    exact ((surface.chartAreaDensity_contDiffAt data center (htarget hcoordinate)).continuousAt.mul
      ((energyDensity_continuous surface data localized localized).continuousAt.comp
        (continuousAt_extChartAt_symm'' (htarget hcoordinate)))).continuousWithinAt
  have hweightedIntegrable : IntegrableOn weightedEnergy compact volume :=
    hweightedContinuous.integrableOn_compact hcompact
  have hweightedZero (coordinate : SurfacePoint)
      (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target \ compact) :
      weightedEnergy coordinate = 0 := by
    have houtside : (extChartAt (𝓡 2) center).symm coordinate ∉ tsupport (cutoff : S → ℝ) := by
      intro hsupport
      apply hcoordinate.2
      exact ⟨(extChartAt (𝓡 2) center).symm coordinate, hsupport,
        (extChartAt (𝓡 2) center).right_inv hcoordinate.1⟩
    change surface.chartAreaDensity data center coordinate *
      energyDensity surface data localized localized ((extChartAt (𝓡 2) center).symm coordinate) = 0
    rw [localizedEnergy_zero_outside surface data cutoff function houtside, mul_zero]
  have hweightedIntegral : (∫ coordinate in compact, weightedEnergy coordinate) =
      energyPairing surface data localized localized := by
    calc
      _ = ∫ coordinate in (extChartAt (𝓡 2) center).target, weightedEnergy coordinate :=
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (isOpen_extChartAt_target center).measurableSet htarget hweightedZero).symm
      _ = ∫ point in (extChartAt (𝓡 2) center).source,
          energyDensity surface data localized localized point ∂surface.inducedAreaMeasure data :=
        (surface.integral_inducedArea_coordinates data center _
          (energyDensity_continuous surface data localized localized)).symm
      _ = energyPairing surface data localized localized := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        exact localizedEnergy_zero_outside surface data cutoff function (fun h => hpoint (hsource h))
  have hpointwise (coordinate : SurfacePoint) (hcoordinate : coordinate ∈ compact) :
      coordinateEnergyDensity coordinateFunction coordinate ≤ coordinateBound * weightedEnergy coordinate := by
    have hequal := EmbeddedSurface.surfaceCoordinateTest_eventuallyEq center localized
      (htarget hcoordinate)
    change coordinateFunction =ᶠ[𝓝 coordinate]
      (localized : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm at hequal
    have hderivative := hequal.fderiv_eq (𝕜 := ℝ)
    change coordinateFunction coordinate ^ 2 + ‖fderiv ℝ coordinateFunction coordinate‖ ^ 2 ≤ _
    rw [hequal.eq_of_nhds, hderivative]
    exact hbound localized coordinate hcoordinate
  calc
    (∫ coordinate, coordinateEnergyDensity coordinateFunction coordinate) =
        ∫ coordinate in compact, coordinateEnergyDensity coordinateFunction coordinate :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hcoordinateZero).symm
    _ ≤ ∫ coordinate in compact, coordinateBound * weightedEnergy coordinate :=
      integral_mono_ae
        ((coordinateEnergy_integrable coordinateFunction hcoordinateSmooth hcoordinateCompact).restrict)
        (hweightedIntegrable.const_mul coordinateBound)
        (ae_restrict_of_forall_mem hcompact.measurableSet hpointwise)
    _ = coordinateBound * energyPairing surface data localized localized := by
      rw [integral_const_mul, hweightedIntegral]
    _ ≤ coordinateBound * (localizationBound * energyPairing surface data function function) :=
      mul_le_mul_of_nonneg_left (hlocalization function) hcoordinateBound
    _ = _ := (mul_assoc _ _ _).symm

end

end JSPPenrose.SurfaceEnergy
