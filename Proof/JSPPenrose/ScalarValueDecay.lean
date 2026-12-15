module

public import JSPPenrose.RegularizedComparison
public import JSPPenrose.CoordinateTruncationGeometry

/-!
A smooth scalar solution tending to zero is bounded above by a fixed
multiple of the constructed exterior supersolution. For nonnegative
solutions this gives inverse-radius value decay.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_exterior_barrier_bound_of_zero_limit
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hequation : ∀ point, (𝓡∂ 3).IsInteriorPoint point →
      data.laplacian function point + data.regularizedLaplacianSource function
        coefficients.drift coefficients.regularizer coefficients.forcing point = 0) :
    ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
      (∀ point, 0 < barrier point) ∧ DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) ∧
      ∃ scalar ≥ (1 : ℝ), ∀ point, function point ≤ scalar * barrier point := by
  obtain ⟨exponent, _hexponent, _hdelta, _hone, barrier, hbarrier, hpositive, hbarrierDecay,
      constant, hconstant, radius, _hradius, hrend, hsupersolution⟩ :=
    coefficients.exists_exterior_supersolution hdecay
  have hcompact : IsCompact (endChart.outerTail radius)ᶜ :=
    endChart.isCompact_compl_outerTail data hdecay hcoreNonempty hrend
  have hcoreSubset : endChart.compactSet ⊆ (endChart.outerTail radius)ᶜ := by
    intro point hpoint htail
    have hsource := endChart.outerTail_subset_source hrend htail
    rw [endChart.chart_source] at hsource
    exact hsource hpoint
  have hratio : Continuous (fun point => function point / barrier point) :=
    hfunction.continuous.div hbarrier.continuous (fun point => (hpositive point).1.ne')
  obtain ⟨maximum, _hmaximum, hmaximal⟩ := hcompact.exists_isMaxOn
    (hcoreNonempty.mono hcoreSubset) hratio.continuousOn
  let scalar := max 1 (function maximum / barrier maximum)
  have hscalar : 1 ≤ scalar := le_max_left _ _
  have hbound : ∀ point, function point ≤ scalar * barrier point := by
    apply coefficients.comparison_with_exterior_supersolution barrier hbarrier exponent constant radius
      hconstant hrend hsupersolution function hfunction scalar hscalar
    · have hbarrierLimit : Tendsto barrier (cocompact M) (𝓝 0) :=
        (endChart.tendsto_cocompact_iff_coordinates data hdecay hcoreNonempty barrier 0).mpr
          (hbarrierDecay.tendsto_zero (by norm_num))
      simpa only [mul_zero, sub_zero] using (hbarrierLimit.const_mul scalar).sub hlimit
    · intro point hpoint
      have hmember : point ∈ (endChart.outerTail radius)ᶜ := by
        rcases hpoint with hsource | hnorm
        · intro htail
          exact hsource (endChart.outerTail_subset_source hrend htail)
        · by_cases hsource : point ∈ endChart.chart.source
          · exact (endChart.mem_compl_outerTail_iff_norm_le hrend hsource).mpr hnorm
          · intro htail
            exact hsource (endChart.outerTail_subset_source hrend htail)
      exact (div_le_iff₀ (hpositive point).1).mp
        ((hmaximal hmember).trans (le_max_right _ _))
    · intro coordinate hcoordinate
      have htarget : coordinate ∈ endChart.chart.target := by
        rw [endChart.chart_target]
        exact hrend.trans_lt hcoordinate
      rw [hequation (endChart.chart.symm coordinate)
        (endChart.source_subset_interior (endChart.chart.map_target htarget))]
  exact ⟨barrier, hbarrier, (fun point => (hpositive point).1), hbarrierDecay, scalar, hscalar, hbound⟩

theorem value_decay_of_zero_limit
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hnonnegative : ∀ point, 0 ≤ function point)
    (hlimit : Tendsto function (cocompact M) (𝓝 0))
    (hequation : ∀ point, (𝓡∂ 3).IsInteriorPoint point →
      data.laplacian function point + data.regularizedLaplacianSource function
        coefficients.drift coefficients.regularizer coefficients.forcing point = 0) :
    DerivativeDecay 0 1 (function ∘ endChart.chart.symm) := by
  obtain ⟨barrier, _hbarrier, _hpositive, hbarrierDecay, scalar, hscalar, hbound⟩ :=
    coefficients.exists_exterior_barrier_bound_of_zero_limit
      hdecay hcoreNonempty function hfunction hlimit hequation
  obtain ⟨constant, hconstant, radius, hradius, hbarrierBound⟩ := hbarrierDecay
  refine ⟨scalar * constant, mul_pos (zero_lt_one.trans_le hscalar) hconstant,
    radius, hradius, ?_⟩
  intro order horder coordinate hcoordinate
  have hzero : order = 0 := Nat.eq_zero_of_le_zero horder
  subst order
  simp only [norm_iteratedFDeriv_zero, Function.comp_apply, Real.norm_eq_abs,
    abs_of_nonneg (hnonnegative _), Nat.cast_zero, add_zero]
  have hbarrierValue := hbarrierBound 0 (by norm_num) coordinate hcoordinate
  simp only [norm_iteratedFDeriv_zero, Function.comp_apply, Nat.cast_zero, add_zero] at hbarrierValue
  calc
    function (endChart.chart.symm coordinate) ≤ scalar * barrier (endChart.chart.symm coordinate) := hbound _
    _ ≤ scalar * ‖barrier (endChart.chart.symm coordinate)‖ :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (zero_le_one.trans hscalar)
    _ ≤ scalar * (constant * ‖coordinate‖ ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_left hbarrierValue (zero_le_one.trans hscalar)
    _ = scalar * constant * ‖coordinate‖ ^ (-(1 : ℝ)) := by ring

end ScalarEquationCoefficients

end

end JSPPenrose
