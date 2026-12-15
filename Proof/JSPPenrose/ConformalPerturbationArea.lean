module

public import JSPPenrose.ConformalArea

/-!
The full minimum enclosing area converges along the affine conformal
family. End decay supplies the global bound on its scalar direction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal NNReal

theorem exists_positive_upperBound_of_tendsto_zero {X : Type*} [TopologicalSpace X]
    (function : X → ℝ) (hcontinuous : Continuous function)
    (hlimit : Tendsto function (cocompact X) (𝓝 0)) :
    ∃ bound > (0 : ℝ), ∀ point, function point ≤ bound := by
  have heventually : ∀ᶠ point in cocompact X, function point < 1 :=
    hlimit.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨compactSet, hcompact, houtside⟩ := mem_cocompact.mp heventually
  obtain ⟨compactBound, hcompactBound⟩ := hcompact.bddAbove_image hcontinuous.continuousOn
  refine ⟨max 1 compactBound, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro point
  by_cases hpoint : point ∈ compactSet
  · exact (hcompactBound ⟨point, hpoint, rfl⟩).trans (le_max_right _ _)
  · exact (houtside hpoint).le.trans (le_max_left _ _)

namespace SmoothInitialData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

theorem conformalPerturbation_minimumArea_bounds (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (bound : ℝ) (hbound : 0 ≤ bound)
    (hupper : ∀ point, direction point ≤ bound) (parameter : ℝ) (hparameter : 0 ≤ parameter) :
    data.minimumSmoothEnclosingArea ≤
        (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).minimumSmoothEnclosingArea ∧
      (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).minimumSmoothEnclosingArea ≤
        (1 + parameter * bound) ^ 4 * data.minimumSmoothEnclosingArea := by
  constructor
  · exact data.minimumSmoothEnclosingArea_mono_conformal
      (fun point => 1 + parameter * direction point)
      (affineConformalFactor_smooth direction hsmooth parameter)
      (affineConformalFactor_pos direction hnonnegative parameter hparameter)
      (affineConformalFactor_one_le direction hnonnegative parameter hparameter)
  · apply data.minimumSmoothEnclosingArea_conformal_le
      (fun point => 1 + parameter * direction point)
      (affineConformalFactor_smooth direction hsmooth parameter)
      (affineConformalFactor_pos direction hnonnegative parameter hparameter)
      (1 + parameter * bound) (by positivity)
    intro point
    nlinarith [hupper point]

theorem conformalPerturbation_minimumArea_tendsto (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (bound : ℝ) (hbound : 0 ≤ bound)
    (hupper : ∀ point, direction point ≤ bound) :
    Tendsto (fun parameter : ℝ≥0 =>
      (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property).minimumSmoothEnclosingArea)
      (𝓝 0) (𝓝 data.minimumSmoothEnclosingArea) := by
  have hcontinuous : Continuous (fun parameter : ℝ≥0 =>
      (1 + (parameter : ℝ) * bound) ^ 4 * data.minimumSmoothEnclosingArea) := by fun_prop
  have hlimit : Tendsto (fun parameter : ℝ≥0 =>
      (1 + (parameter : ℝ) * bound) ^ 4 * data.minimumSmoothEnclosingArea)
      (𝓝 0) (𝓝 data.minimumSmoothEnclosingArea) := by
    simpa only [NNReal.coe_zero, zero_mul, add_zero, one_pow, one_mul] using hcontinuous.tendsto 0
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimit
  · intro parameter
    exact (data.conformalPerturbation_minimumArea_bounds direction hsmooth hnonnegative bound hbound hupper
      parameter parameter.property).1
  · intro parameter
    exact (data.conformalPerturbation_minimumArea_bounds direction hsmooth hnonnegative bound hbound hupper
      parameter parameter.property).2

end SmoothInitialData

namespace AsymptoticEnd

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [ConnectedSpace M]

theorem exists_upperBound_of_directionDecay (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (direction : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    {order : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (hdirection : DerivativeDecay order rate (fun point => direction (endChart.chart.symm point))) :
    ∃ bound > (0 : ℝ), ∀ point, direction point ≤ bound := by
  have hlimit := (endChart.tendsto_cocompact_iff_coordinates data hdecay hcore direction 0).mpr
    (hdirection.tendsto_zero hrate)
  exact exists_positive_upperBound_of_tendsto_zero direction hsmooth.continuous hlimit

theorem conformalPerturbation_minimumArea_tendsto_of_decay (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction) (hnonnegative : ∀ point, 0 ≤ direction point)
    {order : ℕ} {rate : ℝ} (hrate : 0 < rate)
    (hdirection : DerivativeDecay order rate (fun point => direction (endChart.chart.symm point))) :
    Tendsto (fun parameter : ℝ≥0 =>
      (data.conformalPerturbation direction hsmooth hnonnegative parameter parameter.property).minimumSmoothEnclosingArea)
      (𝓝 0) (𝓝 data.minimumSmoothEnclosingArea) := by
  obtain ⟨bound, hbound, hupper⟩ :=
    endChart.exists_upperBound_of_directionDecay data hdecay hcore direction hsmooth hrate hdirection
  exact data.conformalPerturbation_minimumArea_tendsto direction hsmooth hnonnegative bound hbound.le hupper

end AsymptoticEnd

end

end JSPPenrose
