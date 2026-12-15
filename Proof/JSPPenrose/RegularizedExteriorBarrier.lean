module

public import JSPPenrose.ExteriorRadialBarrier
public import JSPPenrose.RegularizedSourceDecay

/-!
Smooth positive extensions of the radial barriers and exterior
supersolutions for the full regularized scalar equation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

theorem coordinateLaplacian_congr_of_eventuallyEq (metric : TensorField)
    {first second : SpatialPoint → ℝ} {point : SpatialPoint}
    (hequal : first =ᶠ[𝓝 point] second) :
    coordinateLaplacian metric first point = coordinateLaplacian metric second point := by
  have hpartial (i : SpatialIndex) :
      partialDerivative i first =ᶠ[𝓝 point] partialDerivative i second := by
    filter_upwards [hequal.fderiv (𝕜 := ℝ)] with other hother
    exact congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection i)) hother
  have hfirst (i : SpatialIndex) : partialDerivative i first point = partialDerivative i second point :=
    (hpartial i).eq_of_nhds
  have hsecond (i j : SpatialIndex) :
      partialDerivative i (partialDerivative j first) point =
        partialDerivative i (partialDerivative j second) point :=
    congrArg (fun derivative : SpatialPoint →L[ℝ] ℝ => derivative (spatialDirection i))
      ((hpartial j).fderiv_eq (𝕜 := ℝ))
  simp only [coordinateLaplacian, tensorTrace, coordinateHessian, hsecond, hfirst]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace AsymptoticEnd

theorem exists_smooth_positive_exterior_radial_barrier [T2Space M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (exponent : ℝ) (hexponent : 0 < exponent) :
    ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
      (∀ point, 0 < barrier point ∧ barrier point ≤ 1) ∧
      DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) ∧
      ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
        ∀ point : SpatialPoint, radius < ‖point‖ →
          barrier (endChart.chart.symm point) = exteriorRadialBarrier exponent point := by
  have hvalues (point : SpatialPoint) (hpoint : point ∈ endChart.chart.target) :
      0 < exteriorRadialBarrier exponent point ∧ exteriorRadialBarrier exponent point ≤ 1 := by
    have hnonzero : point ≠ 0 := by
      apply norm_pos_iff.mp
      have hradius : endChart.radius < ‖point‖ := by
        simpa only [endChart.chart_target, mem_ofPred_eq] using hpoint
      exact endChart.radius_pos.trans hradius
    refine ⟨exteriorRadialBarrier_pos exponent hexponent point hnonzero, ?_⟩
    exact (sub_le_self _ (euclideanDecayWeight_pos (1 + exponent) point).le).trans
      (euclideanDecayWeight_le_one 1 (by norm_num) point)
  obtain ⟨barrier, hsmooth, hpositive, radius, hradius, hrend, htail⟩ :=
    endChart.exists_smooth_positive_radial_extension data hdecay (exteriorRadialBarrier exponent)
      (exteriorRadialBarrier_contDiff exponent) hvalues
  refine ⟨barrier, hsmooth, hpositive, ?_, radius, hradius, hrend, htail⟩
  exact (exteriorRadialBarrier_derivativeDecay exponent hexponent.le).congr_tail radius
    (fun point hpoint => (htail point hpoint).symm)

theorem exists_smooth_exterior_laplacian_barrier [T2Space M]
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : endChart.HasRequiredDecay data) (maximumExponent : ℝ) (hmaximum : 0 < maximumExponent) :
    ∃ exponent > (0 : ℝ), exponent < maximumExponent ∧ exponent < 1 ∧
      ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
        (∀ point, 0 < barrier point ∧ barrier point ≤ 1) ∧
        DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) ∧
        ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
          ∀ point : SpatialPoint, radius < ‖point‖ →
            data.laplacian barrier (endChart.chart.symm point) ≤
              -constant * ‖point‖ ^ (-(3 + exponent)) := by
  obtain ⟨exponent, hexponent, hmaximumExponent, hone, constant, hc, radialRadius,
    hradialRadius, hradialEnd, hradialBound⟩ :=
      endChart.exists_exterior_radial_laplacian_barrier data hdecay maximumExponent hmaximum
  obtain ⟨barrier, hsmooth, hpositive, hbarrierDecay, tailRadius, htailRadius, _, htail⟩ :=
    endChart.exists_smooth_positive_exterior_radial_barrier data hdecay exponent hexponent
  let radius := max radialRadius tailRadius
  refine ⟨exponent, hexponent, hmaximumExponent, hone, barrier, hsmooth, hpositive,
    hbarrierDecay, constant, hc, radius, hradialRadius.trans_le (le_max_left _ _),
    hradialEnd.trans (le_max_left _ _), ?_⟩
  intro point hpoint
  have hradialPoint := (le_max_left radialRadius tailRadius).trans_lt hpoint
  have htailPoint := (le_max_right radialRadius tailRadius).trans_lt hpoint
  have htarget : point ∈ endChart.chart.target := by
    simpa only [endChart.chart_target, mem_ofPred_eq] using hradialEnd.trans_lt hradialPoint
  have hequal : (barrier ∘ endChart.chart.symm) =ᶠ[𝓝 point] exteriorRadialBarrier exponent := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds htailPoint] with other hother
    exact htail other hother
  rw [endChart.laplacian_eq_coordinates data barrier hsmooth htarget,
    coordinateLaplacian_congr_of_eventuallyEq _ hequal]
  exact (hradialBound point hradialPoint).2

end AsymptoticEnd

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_exterior_supersolution [T2Space M]
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) :
    ∃ exponent > (0 : ℝ), exponent < coefficients.delta ∧ exponent < 1 ∧
      ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
        (∀ point, 0 < barrier point ∧ barrier point ≤ 1) ∧
        DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) ∧
        ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
          ∀ point : SpatialPoint, radius < ‖point‖ →
            data.laplacian barrier (endChart.chart.symm point) +
                data.regularizedLaplacianSource barrier coefficients.drift coefficients.regularizer
                  coefficients.forcing (endChart.chart.symm point) ≤
              -constant * ‖point‖ ^ (-(3 + exponent)) := by
  obtain ⟨exponent, hexponent, hdelta, hone, barrier, hsmooth, hpositive, hbarrierDecay,
    constant, hc, laplacianRadius, hlaplacianRadius, hrend, hlaplacian⟩ :=
      endChart.exists_smooth_exterior_laplacian_barrier data hdecay coefficients.delta coefficients.delta_pos
  have hsource := coefficients.source_decay barrier hsmooth hdecay (hbarrierDecay.mono_order (by norm_num))
  obtain ⟨sourceRadius, _, hsourceBound⟩ :=
    hsource.eventually_norm_le_rpow (show 3 + exponent < 3 + coefficients.delta by linarith)
      (constant / 2) (by positivity)
  let radius := max laplacianRadius sourceRadius
  refine ⟨exponent, hexponent, hdelta, hone, barrier, hsmooth, hpositive, hbarrierDecay,
    constant / 2, by positivity, radius, hlaplacianRadius.trans_le (le_max_left _ _),
    hrend.trans (le_max_left _ _), ?_⟩
  intro point hpoint
  have hsourcePoint := hsourceBound point ((le_max_right _ _).trans_lt hpoint)
  simp only [Function.comp_def, Real.norm_eq_abs] at hsourcePoint
  have hsourceUpper := le_abs_self (data.regularizedLaplacianSource barrier coefficients.drift
    coefficients.regularizer coefficients.forcing (endChart.chart.symm point))
  have hlaplacianPoint := hlaplacian point ((le_max_left _ _).trans_lt hpoint)
  linarith

end ScalarEquationCoefficients

end

end JSPPenrose
