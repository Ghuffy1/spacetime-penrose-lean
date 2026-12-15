module

public import JSPPenrose.LocalScalarComparison

/-!
The scalar equation on compact truncations has a uniform exterior bound
in terms of a maximum on one fixed compact core. The bound follows from
the constructed exterior supersolution and local C2 comparison. The
normalized zero extension is controlled by one decaying function.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_uniform_core_tail_bound_on [T2Space M] [ConnectedSpace M]
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∃ barrier : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ barrier ∧
        (∀ point, 0 < barrier point ∧ barrier point ≤ 1) ∧
        DerivativeDecay 2 1 (barrier ∘ endChart.chart.symm) ∧
        Tendsto barrier (cocompact M) (𝓝 0) ∧
        IsCompact (endChart.outerTail radius)ᶜ ∧
        ∃ constant > (0 : ℝ), ∀ domain : Set M, IsCompact domain →
          (endChart.outerTail radius)ᶜ ⊆ domain →
          ∀ function : M → ℝ, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function domain →
          (∀ point ∈ domain, point ∉ interior domain → function point = 0) →
          (∀ point : BoundaryPoint M, point.val ∈ interior domain →
            mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) < 0) →
          (∀ point ∈ interior domain, (𝓡∂ 3).IsInteriorPoint point →
            data.laplacian function point + data.regularizedLaplacianSource function
              coefficients.drift coefficients.regularizer coefficients.forcing point = 0) →
          ∃ maximum ∈ (endChart.outerTail radius)ᶜ,
            IsMaxOn function (endChart.outerTail radius)ᶜ maximum ∧ 0 ≤ function maximum ∧
            ∀ point ∈ domain, 0 ≤ function point ∧
              function point ≤ constant * (1 + function maximum) * barrier point := by
  obtain ⟨exponent, hexponent, _, _, barrier, hbarrier, hpositive, hbarrierDecay,
    sourceConstant, hsourceConstant, radius, hradius, hrend, hsupersolution⟩ :=
    coefficients.exists_exterior_supersolution hdecay
  have hcoreCompact := endChart.isCompact_compl_outerTail data hdecay hcoreNonempty hrend
  have hbarrierLimit : Tendsto barrier (cocompact M) (𝓝 0) :=
    (endChart.tendsto_cocompact_iff_coordinates data hdecay hcoreNonempty barrier 0).mpr
      (hbarrierDecay.tendsto_zero (by norm_num))
  have hcoreInclusion : endChart.compactSet ⊆ (endChart.outerTail radius)ᶜ := by
    intro point hpoint htail
    have hsource := endChart.outerTail_subset_source hrend htail
    rw [endChart.chart_source] at hsource
    exact hsource hpoint
  obtain ⟨lower, hlower, hlowerBound⟩ := hcoreCompact.exists_forall_le'
    hbarrier.continuous.continuousOn (fun point _ => (hpositive point).1)
  let constant : ℝ := max 1 lower⁻¹
  have hconstantOne : 1 ≤ constant := le_max_left _ _
  have hconstant : 0 < constant := zero_lt_one.trans_le hconstantOne
  have hscaledLower (point : M) (hpoint : point ∈ (endChart.outerTail radius)ᶜ) :
      1 ≤ constant * barrier point := by
    calc
      1 = lower⁻¹ * lower := (inv_mul_cancel₀ hlower.ne').symm
      _ ≤ constant * barrier point :=
        mul_le_mul (le_max_right _ _) (hlowerBound point hpoint) hlower.le hconstant.le
  refine ⟨radius, hradius, hrend, barrier, hbarrier, hpositive, hbarrierDecay,
    hbarrierLimit, hcoreCompact, constant, hconstant, ?_⟩
  intro domain hdomain hcontains function hfunction houter hneumann hequation
  have hnonnegative : ∀ point ∈ domain, 0 ≤ function point := by
    apply data.nonnegative_on_compact_of_laplacian_neg_on function domain hdomain hfunction.continuousOn
    · intro point hpoint
      exact hfunction.contMDiffAt (mem_interior_iff_mem_nhds.mp hpoint)
    · intro point hpoint hboundary
      simpa only [houter point hpoint hboundary] using (le_refl (0 : ℝ))
    · exact hneumann
    · intro point hpoint hintrinsic
      have hdrift : 0 ≤ coefficients.drift point :=
        (Real.sqrt_nonneg _).trans (coefficients.drift_dominates point)
      have hsource : 0 < data.regularizedLaplacianSource function coefficients.drift
          coefficients.regularizer coefficients.forcing point :=
        add_pos_of_nonneg_of_pos (mul_nonneg hdrift (Real.sqrt_nonneg _))
          (coefficients.forcing_pos point)
      have heq := hequation point hpoint hintrinsic
      linarith
  obtain ⟨maximum, hmaximumCore, hmaximum⟩ := hcoreCompact.exists_isMaxOn
    (hcoreNonempty.mono hcoreInclusion) (hfunction.continuousOn.mono hcontains)
  have hmaximumNonnegative := hnonnegative maximum (hcontains hmaximumCore)
  let scalar := constant * (1 + function maximum)
  have hscalar : 1 ≤ scalar := by
    change 1 ≤ constant * (1 + function maximum)
    calc
      1 = 1 * 1 := (one_mul 1).symm
      _ ≤ constant * (1 + function maximum) :=
        mul_le_mul hconstantOne (by linarith) zero_le_one hconstant.le
  have hbound : ∀ point ∈ domain, function point ≤ scalar * barrier point := by
    apply coefficients.comparison_on_compact_outside_core_on function (fun point => scalar * barrier point)
      domain (endChart.outerTail radius)ᶜ hdomain hfunction.continuousOn
      (continuous_const.mul hbarrier.continuous).continuousOn
      (fun point hpoint => hfunction.contMDiffAt (mem_interior_iff_mem_nhds.mp hpoint))
      (fun point _ => (contMDiffAt_const.mul hbarrier.contMDiffAt).of_le (by norm_num))
    · intro point hpoint
      have hmax := hmaximum hpoint.2
      have hlowerPoint := hscaledLower point hpoint.2
      dsimp [scalar]
      calc
        function point ≤ function maximum := hmax
        _ ≤ 1 + function maximum := by linarith
        _ = (1 + function maximum) * 1 := (mul_one _).symm
        _ ≤ (1 + function maximum) * (constant * barrier point) :=
          mul_le_mul_of_nonneg_left hlowerPoint (by linarith)
        _ = constant * (1 + function maximum) * barrier point := by ring
    · intro point hpoint hboundary
      rw [houter point hpoint hboundary]
      exact mul_nonneg (zero_le_one.trans hscalar) (hpositive point).1.le
    · intro point _ hnotCore
      have htail : point ∈ endChart.outerTail radius := by simpa only [mem_compl_iff, not_not] using hnotCore
      exact endChart.source_subset_interior (endChart.outerTail_subset_source hrend htail)
    · intro point hpoint hnotCore
      have htail : point ∈ endChart.outerTail radius := by simpa only [mem_compl_iff, not_not] using hnotCore
      exact (hequation point hpoint
        (endChart.source_subset_interior (endChart.outerTail_subset_source hrend htail))).ge
    · intro point _ hnotCore
      have htail : point ∈ endChart.outerTail radius := by simpa only [mem_compl_iff, not_not] using hnotCore
      obtain ⟨coordinate, hcoordinate, rfl⟩ := htail
      have hbase := hsupersolution coordinate hcoordinate
      have hoperator := coefficients.operator_affine_le barrier hbarrier 0 scalar hscalar
        (endChart.chart.symm coordinate)
      simp only [zero_add] at hoperator
      have hnorm : 0 < ‖coordinate‖ := (endChart.radius_pos.trans_le hrend).trans hcoordinate
      have hnegative : data.laplacian barrier (endChart.chart.symm coordinate) +
          data.regularizedLaplacianSource barrier coefficients.drift coefficients.regularizer
            coefficients.forcing (endChart.chart.symm coordinate) < 0 :=
        lt_of_le_of_lt hbase (mul_neg_of_neg_of_pos (neg_neg_of_pos hsourceConstant)
          (Real.rpow_pos_of_pos hnorm _))
      exact hoperator.trans_lt (mul_neg_of_pos_of_neg (zero_lt_one.trans_le hscalar) hnegative)
  exact ⟨maximum, hmaximumCore, hmaximum, hmaximumNonnegative,
    fun point hpoint => ⟨hnonnegative point hpoint, hbound point hpoint⟩⟩

end ScalarEquationCoefficients

def zeroExtendedNormalize {X : Type*} (domain : Set X) (function : X → ℝ) (maximum : ℝ) : X → ℝ := by
  classical
  exact fun point => if point ∈ domain then function point / maximum else 0

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem zeroExtendedNormalize_eq_one
    (domain : Set M) (function : M → ℝ) (point : M)
    (hpoint : point ∈ domain) (hpositive : 0 < function point) :
    zeroExtendedNormalize domain function (function point) point = 1 := by
  classical
  simp only [zeroExtendedNormalize, ite_eq_left hpoint, div_self hpositive.ne']

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem zeroExtendedNormalize_abs_le
    (domain : Set M) (function barrier : M → ℝ) (maximum constant : ℝ)
    (hmaximum : 1 ≤ maximum) (hconstant : 0 ≤ constant)
    (hbarrier : ∀ point, 0 ≤ barrier point)
    (hbound : ∀ point ∈ domain, 0 ≤ function point ∧
      function point ≤ constant * (1 + maximum) * barrier point) :
    ∀ point, |zeroExtendedNormalize domain function maximum point| ≤
      2 * constant * barrier point := by
  classical
  intro point
  have hmaximumPositive : 0 < maximum := zero_lt_one.trans_le hmaximum
  by_cases hpoint : point ∈ domain
  · rw [zeroExtendedNormalize, ite_eq_left hpoint, abs_div,
      abs_of_nonneg (hbound point hpoint).1, abs_of_pos hmaximumPositive]
    apply (div_le_iff₀ hmaximumPositive).mpr
    calc
      function point ≤ constant * (1 + maximum) * barrier point := (hbound point hpoint).2
      _ ≤ constant * (2 * maximum) * barrier point :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : 1 + maximum ≤ 2 * maximum) hconstant)
          (hbarrier point)
      _ = (2 * constant * barrier point) * maximum := by ring
  · simp only [zeroExtendedNormalize, ite_eq_right hpoint, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hconstant) (hbarrier point)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem normalized_common_tail_tends_zero
    (barrier : M → ℝ) (constant : ℝ)
    (hbarrier : Tendsto barrier (cocompact M) (𝓝 0)) :
    Tendsto (fun point => 2 * constant * barrier point) (cocompact M) (𝓝 0) := by
  simpa only [mul_zero] using hbarrier.const_mul (2 * constant)

end

end JSPPenrose
