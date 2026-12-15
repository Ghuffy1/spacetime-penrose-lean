module

public import JSPPenrose.SurfaceEnergySpace
public import JSPPenrose.SurfaceLaplacianCoordinates
public import JSPPenrose.SurfaceCoordinateTest
public import JSPPenrose.CompactSupportRellich

/-!
Uniform comparison of the genuine surface energy with coordinate H1
energy on a fixed compact part of a surface chart.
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

def coordinateEnergyDensity (function : SurfacePoint → ℝ) (coordinate : SurfacePoint) : ℝ :=
  function coordinate ^ 2 + ‖fderiv ℝ function coordinate‖ ^ 2

def localizedFunction (cutoff function : smoothFunctions S) : smoothFunctions S :=
  ⟨(cutoff : S → ℝ) * (function : S → ℝ), cutoff.property.mul function.property⟩

theorem coordinateEnergyDensity_nonneg (function : SurfacePoint → ℝ) (coordinate : SurfacePoint) :
    0 ≤ coordinateEnergyDensity function coordinate := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem coordinate_derivative_sq_le (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (function : S → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡 2) center).symm coordinate)) (index : Fin 2) :
    (SurfaceCalculus.partialDerivative index (function ∘ (extChartAt (𝓡 2) center).symm)
      coordinate) ^ 2 ≤
      gradientPairing surface data function function ((extChartAt (𝓡 2) center).symm coordinate) *
        surface.surfaceChartMetric data center coordinate index index := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have htarget : coordinate ∈ (chartAt SurfacePoint center).target := by
    rwa [EmbeddedSurface.surfaceChart_target_eq center] at hcoordinate
  have h := real_inner_mul_inner_self_le
    (surface.surfaceGradient data function ((chartAt SurfacePoint center).symm coordinate))
    (EmbeddedSurface.surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate))
  rw [← pow_two] at h
  change (surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
    (surface.surfaceGradient data function ((chartAt SurfacePoint center).symm coordinate))
    (EmbeddedSurface.surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate))) ^ 2 ≤
      gradientPairing surface data function function ((chartAt SurfacePoint center).symm coordinate) *
        surface.inducedMetric data ((chartAt SurfacePoint center).symm coordinate)
          (EmbeddedSurface.surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate))
          (EmbeddedSurface.surfaceCoordinateVector center index ((chartAt SurfacePoint center).symm coordinate)) at h
  rw [surface.surfaceGradient_pairing,
    EmbeddedSurface.surfaceCoordinateVector_derivative center index htarget hfunction,
    ← surface.surfaceChartMetric_apply data center htarget index index] at h
  exact h

theorem coordinateEnergyDensity_le_weighted_energy (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (function : S → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (extChartAt (𝓡 2) center).target)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡 2) center).symm coordinate)) :
    coordinateEnergyDensity (function ∘ (extChartAt (𝓡 2) center).symm) coordinate ≤
      ((1 + ∑ index, surface.surfaceChartMetric data center coordinate index index) /
        surface.chartAreaDensity data center coordinate) *
      (surface.chartAreaDensity data center coordinate *
        energyDensity surface data function function ((extChartAt (𝓡 2) center).symm coordinate)) := by
  have hdensity := surface.chartAreaDensity_pos data center hcoordinate
  have hdiagonal (index : Fin 2) : 0 ≤ surface.surfaceChartMetric data center coordinate index index := by
    have htarget : coordinate ∈ (chartAt SurfacePoint center).target := by
      rwa [EmbeddedSurface.surfaceChart_target_eq center] at hcoordinate
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    rw [surface.surfaceChartMetric_apply data center htarget index index]
    exact (real_inner_self_nonneg (x := EmbeddedSurface.surfaceCoordinateVector
      center index ((chartAt SurfacePoint center).symm coordinate)))
  have htrace : 0 ≤ ∑ index, surface.surfaceChartMetric data center coordinate index index :=
    Finset.sum_nonneg (fun index _ => hdiagonal index)
  have hgradient := surface.surfaceGradient_energy_nonneg data function
    ((extChartAt (𝓡 2) center).symm coordinate)
  have hderivative : ‖fderiv ℝ (function ∘ (extChartAt (𝓡 2) center).symm) coordinate‖ ^ 2 ≤
      gradientPairing surface data function function ((extChartAt (𝓡 2) center).symm coordinate) *
        ∑ index, surface.surfaceChartMetric data center coordinate index index := by
    rw [CompactSupportRellich.norm_sq_clm_eq_sum_apply_single]
    calc
      _ ≤ ∑ index, gradientPairing surface data function function
          ((extChartAt (𝓡 2) center).symm coordinate) *
          surface.surfaceChartMetric data center coordinate index index :=
        Finset.sum_le_sum (fun index _ => coordinate_derivative_sq_le surface data center function
          hcoordinate hfunction index)
      _ = _ := (Finset.mul_sum ..).symm
  have hcancel : ((1 + ∑ index, surface.surfaceChartMetric data center coordinate index index) /
      surface.chartAreaDensity data center coordinate) *
      (surface.chartAreaDensity data center coordinate *
        energyDensity surface data function function ((extChartAt (𝓡 2) center).symm coordinate)) =
        (1 + ∑ index, surface.surfaceChartMetric data center coordinate index index) *
          energyDensity surface data function function ((extChartAt (𝓡 2) center).symm coordinate) := by
    field_simp [hdensity.ne']
  rw [hcancel]
  change function ((extChartAt (𝓡 2) center).symm coordinate) ^ 2 +
    ‖fderiv ℝ (function ∘ (extChartAt (𝓡 2) center).symm) coordinate‖ ^ 2 ≤
      (1 + ∑ index, surface.surfaceChartMetric data center coordinate index index) *
        (function ((extChartAt (𝓡 2) center).symm coordinate) *
          function ((extChartAt (𝓡 2) center).symm coordinate) +
          gradientPairing surface data function function ((extChartAt (𝓡 2) center).symm coordinate))
  have hextra := mul_nonneg htrace
    (sq_nonneg (function ((extChartAt (𝓡 2) center).symm coordinate)))
  change 0 ≤ gradientPairing surface data function function
    ((extChartAt (𝓡 2) center).symm coordinate) at hgradient
  nlinarith

theorem exists_uniform_coordinateEnergy_bound (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set SurfacePoint)
    (hcompact : IsCompact compact) (htarget : compact ⊆ (extChartAt (𝓡 2) center).target) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ function : smoothFunctions S, ∀ coordinate ∈ compact,
      coordinateEnergyDensity ((function : S → ℝ) ∘ (extChartAt (𝓡 2) center).symm) coordinate ≤
        bound * (surface.chartAreaDensity data center coordinate *
          energyDensity surface data function function ((extChartAt (𝓡 2) center).symm coordinate)) := by
  let ratio := fun coordinate =>
    (1 + ∑ index, surface.surfaceChartMetric data center coordinate index index) /
      surface.chartAreaDensity data center coordinate
  have hratio : ContinuousOn ratio compact := by
    intro coordinate hcoordinate
    have hsum : ContinuousAt
        (fun x => ∑ index, surface.surfaceChartMetric data center x index index) coordinate := by
      have hinverse := (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := ∞) center).contMDiffAt
        (extChartAt_target_mem_nhds' (htarget hcoordinate))
      have hpoint := (extChartAt (𝓡 2) center).map_target (htarget hcoordinate)
      have hentry (index : Fin 2) : ContDiffAt ℝ ∞
          (fun x => surface.surfaceChartMetric data center x index index) coordinate := by
        exact ((surface.coordinateMetric_entry_contMDiffAt data center _ index index
          (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using hpoint)).comp
          coordinate hinverse).contDiffAt
      exact (ContDiffAt.sum (fun index _ => hentry index)).continuousAt
    exact ((continuousAt_const.add hsum).div
      (surface.chartAreaDensity_contDiffAt data center (htarget hcoordinate)).continuousAt
      (surface.chartAreaDensity_pos data center (htarget hcoordinate)).ne').continuousWithinAt
  obtain ⟨rawBound, hrawBound⟩ := hcompact.exists_bound_of_continuousOn hratio
  refine ⟨max 0 rawBound, le_max_left _ _, ?_⟩
  intro function coordinate hcoordinate
  have hbound : ratio coordinate ≤ max 0 rawBound :=
    (le_abs_self _).trans ((hrawBound coordinate hcoordinate).trans (le_max_right _ _))
  apply (coordinateEnergyDensity_le_weighted_energy surface data center function (htarget hcoordinate)
    (function.property.mdifferentiableAt (by simp))).trans
  exact mul_le_mul_of_nonneg_right hbound (mul_nonneg
    (surface.chartAreaDensity_nonneg data center coordinate)
    (add_nonneg (mul_self_nonneg _) (surface.surfaceGradient_energy_nonneg data function _)))

theorem exists_localization_energy_bound (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (cutoff : smoothFunctions S) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ function : smoothFunctions S,
      energyPairing surface data (localizedFunction cutoff function) (localizedFunction cutoff function) ≤
        bound * energyPairing surface data function function := by
  have hcutoff : Continuous (fun point => (cutoff : S → ℝ) point ^ 2 +
      gradientPairing surface data cutoff (cutoff : S → ℝ) point) :=
    (cutoff.property.continuous.pow 2).add (gradientPairing_continuous surface data cutoff cutoff)
  obtain ⟨rawBound, hrawBound⟩ := isCompact_univ.exists_bound_of_continuousOn hcutoff.continuousOn
  let magnitude := max 0 rawBound
  have hmagnitude : 0 ≤ magnitude := le_max_left _ _
  have hpointwise (function : smoothFunctions S) (point : S) :
      energyDensity surface data (localizedFunction cutoff function)
          (localizedFunction cutoff function) point ≤
        (3 * magnitude) * energyDensity surface data function (function : S → ℝ) point := by
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    have htotal : (cutoff : S → ℝ) point ^ 2 + gradientPairing surface data cutoff (cutoff : S → ℝ) point ≤ magnitude :=
      (le_abs_self _).trans ((hrawBound point (mem_univ point)).trans (le_max_right _ _))
    have hc := surface.surfaceGradient_energy_nonneg data (cutoff : S → ℝ) point
    have hf := surface.surfaceGradient_energy_nonneg data (function : S → ℝ) point
    have hnorm : ‖surface.surfaceGradient data (localizedFunction cutoff function) point‖ ^ 2 ≤
        2 * ((cutoff : S → ℝ) point ^ 2 * ‖surface.surfaceGradient data (function : S → ℝ) point‖ ^ 2) +
        2 * ((function : S → ℝ) point ^ 2 * ‖surface.surfaceGradient data (cutoff : S → ℝ) point‖ ^ 2) := by
      change ‖surface.surfaceGradient data ((cutoff : S → ℝ) * (function : S → ℝ)) point‖ ^ 2 ≤ _
      rw [surface.surfaceGradient_mul data (cutoff.property.mdifferentiableAt (by simp))
        (function.property.mdifferentiableAt (by simp))]
      have htriangle := norm_add_le ((cutoff : S → ℝ) point • surface.surfaceGradient data (function : S → ℝ) point)
        ((function : S → ℝ) point • surface.surfaceGradient data (cutoff : S → ℝ) point)
      have htriangleSq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr htriangle
      have hcross := sq_nonneg (‖(cutoff : S → ℝ) point • surface.surfaceGradient data (function : S → ℝ) point‖ -
        ‖(function : S → ℝ) point • surface.surfaceGradient data (cutoff : S → ℝ) point‖)
      simp only [norm_smul, Real.norm_eq_abs] at htriangleSq hcross ⊢
      have hfirstSquare :
          (|(cutoff : S → ℝ) point| * ‖surface.surfaceGradient data (function : S → ℝ) point‖) ^ 2 =
            (cutoff : S → ℝ) point ^ 2 * ‖surface.surfaceGradient data (function : S → ℝ) point‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      have hsecondSquare :
          (|(function : S → ℝ) point| * ‖surface.surfaceGradient data (cutoff : S → ℝ) point‖) ^ 2 =
            (function : S → ℝ) point ^ 2 * ‖surface.surfaceGradient data (cutoff : S → ℝ) point‖ ^ 2 := by
        rw [mul_pow, sq_abs]
      nlinarith only [htriangleSq, hcross, hfirstSquare, hsecondSquare]
    have hself (value : S → ℝ) : ‖surface.surfaceGradient data value point‖ ^ 2 =
        gradientPairing surface data value value point := (real_inner_self_eq_norm_sq (surface.surfaceGradient data value point)).symm
    rw [hself, hself, hself] at hnorm
    change 0 ≤ gradientPairing surface data cutoff (cutoff : S → ℝ) point at hc
    change 0 ≤ gradientPairing surface data function (function : S → ℝ) point at hf
    have hcutoffValue : (cutoff : S → ℝ) point ^ 2 ≤ magnitude := by nlinarith
    have hcutoffGradient : gradientPairing surface data cutoff (cutoff : S → ℝ) point ≤ magnitude := by
      nlinarith [sq_nonneg ((cutoff : S → ℝ) point)]
    have hvalueBound := mul_le_mul_of_nonneg_right hcutoffValue (sq_nonneg ((function : S → ℝ) point))
    have hfirstBound := mul_le_mul_of_nonneg_right hcutoffValue hf
    have hsecondBound := mul_le_mul_of_nonneg_right hcutoffGradient (sq_nonneg ((function : S → ℝ) point))
    change ((cutoff : S → ℝ) point * (function : S → ℝ) point) * ((cutoff : S → ℝ) point * (function : S → ℝ) point) +
      gradientPairing surface data (localizedFunction cutoff function)
        (localizedFunction cutoff function) point ≤
      (3 * magnitude) * ((function : S → ℝ) point * (function : S → ℝ) point + gradientPairing surface data function (function : S → ℝ) point)
    nlinarith [mul_nonneg hmagnitude hf]
  refine ⟨3 * magnitude, mul_nonneg (by norm_num) hmagnitude, ?_⟩
  intro function
  calc
    energyPairing surface data (localizedFunction cutoff function) (localizedFunction cutoff function) ≤
        ∫ point, (3 * magnitude) * energyDensity surface data function (function : S → ℝ) point
          ∂surface.inducedAreaMeasure data :=
      integral_mono (energyDensity_integrable surface data (localizedFunction cutoff function)
        (localizedFunction cutoff function))
        ((energyDensity_integrable surface data function function).const_mul (3 * magnitude)) (hpointwise function)
    _ = _ := integral_const_mul _ _

end

end JSPPenrose.SurfaceEnergy
