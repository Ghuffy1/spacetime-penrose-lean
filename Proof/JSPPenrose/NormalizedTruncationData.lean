module

public import JSPPenrose.ScalarCoreMaximumBound
public import JSPPenrose.CorrectedScalarLocalInputs

/-!
Compact-domain scalar solutions with diverging fixed-core maxima yield
normalized functions with a common decaying bound and compactly attained
unit normalization. Their scaled PDE and original-boundary data follow
from the local normalization identities.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_uniform_normalized_truncation_data [T2Space M] [ConnectedSpace M]
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∃ tailBound : M → ℝ, Continuous tailBound ∧
        (∀ point, 0 ≤ tailBound point) ∧ Tendsto tailBound (cocompact M) (𝓝 0) ∧
        IsCompact (endChart.outerTail radius)ᶜ ∧
        ∀ domain : ℕ → Set M, (∀ index, IsCompact (domain index)) →
          (∀ index, (endChart.outerTail radius)ᶜ ⊆ domain index) →
          (∀ point, ∀ᶠ index in atTop, point ∈ interior (domain index)) →
          ∀ sequence : ℕ → M → ℝ,
          (∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index)) →
          (∀ index point, point ∈ domain index → point ∉ interior (domain index) → sequence index point = 0) →
          (∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
            mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1) →
          (∀ index point, point ∈ interior (domain index) → (𝓡∂ 3).IsInteriorPoint point →
            data.laplacian (sequence index) point + data.regularizedLaplacianSource (sequence index)
              coefficients.drift coefficients.regularizer coefficients.forcing point = 0) →
          (∀ index, 1 ≤ scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)) →
          Tendsto (fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index))
            atTop atTop →
          let maximum := fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)
          let normalized := fun index => zeroExtendedNormalize (domain index) (sequence index) (maximum index)
          let scale := fun index => (maximum index)⁻¹
          (∀ index, 0 < scale index ∧ scale index ≤ 1) ∧
          Tendsto scale atTop (𝓝 0) ∧
          (∀ index point, |normalized index point| ≤ tailBound point) ∧
          (∀ index, ∃ point ∈ (endChart.outerTail radius)ᶜ ∩ domain index,
            |normalized index point| = 1) ∧
          (∀ index point, point ∈ interior (domain index) →
            ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (normalized index) point) ∧
          (∀ index point, point ∈ interior (domain index) → (𝓡∂ 3).IsInteriorPoint point →
            -data.laplacian (normalized index) point =
              data.regularizedLaplacianSource (normalized index) coefficients.drift
                (fun other => scale index * coefficients.regularizer other)
                (fun other => scale index * coefficients.forcing other) point) ∧
          (∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
            mvfderiv (I := 𝓡∂ 3) (normalized index) point.val
              (data.boundaryUnitNormal.value point) = -scale index) := by
  obtain ⟨radius, hradius, hrend, barrier, hbarrier, hpositive, _, hbarrierLimit,
    hcoreCompact, constant, hconstant, hestimate⟩ :=
    coefficients.exists_uniform_core_tail_bound_on hdecay hcoreNonempty
  refine ⟨radius, hradius, hrend, fun point => 2 * constant * barrier point,
    continuous_const.mul hbarrier.continuous, ?_,
    normalized_common_tail_tends_zero barrier constant hbarrierLimit, hcoreCompact, ?_⟩
  · intro point
    exact mul_nonneg (mul_nonneg (by norm_num) hconstant.le) (hpositive point).1.le
  intro domain hdomain hcontains hcover sequence hsmooth houter hneumann hequation hlarge hdiverges
  let maximum := fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)
  let normalized := fun index => zeroExtendedNormalize (domain index) (sequence index) (maximum index)
  let scale := fun index => (maximum index)⁻¹
  have hmaximum (index : ℕ) : 0 < maximum index := zero_lt_one.trans_le (hlarge index)
  have hbounds (index : ℕ) : ∃ point ∈ (endChart.outerTail radius)ᶜ,
      sequence index point = maximum index ∧
      ∀ other ∈ domain index, 0 ≤ sequence index other ∧
        sequence index other ≤ constant * (1 + maximum index) * barrier other := by
    obtain ⟨point, hpoint, hmax, _, hbound⟩ := hestimate (domain index) (hdomain index) (hcontains index)
      (sequence index) (hsmooth index) (houter index) (by
        intro boundaryPoint hboundaryPoint
        rw [hneumann index boundaryPoint hboundaryPoint]
        norm_num) (hequation index)
    have hvalue : maximum index = sequence index point :=
      scalarCoreMaximum_eq_of_isMaxOn _ _ hpoint hmax
    exact ⟨point, hpoint, hvalue.symm, by simpa only [hvalue] using hbound⟩
  refine ⟨?_, tendsto_inv_atTop_zero.comp hdiverges, ?_, ?_, ?_, ?_, ?_⟩
  · intro index
    exact ⟨inv_pos.mpr (hmaximum index), inv_le_one_of_one_le₀ (hlarge index)⟩
  · intro index point
    obtain ⟨_, _, _, hbound⟩ := hbounds index
    exact zeroExtendedNormalize_abs_le (domain index) (sequence index) barrier (maximum index) constant
      (hlarge index) hconstant.le (fun other => (hpositive other).1.le) hbound point
  · intro index
    obtain ⟨point, hpoint, hvalue, _⟩ := hbounds index
    refine ⟨point, ⟨hpoint, hcontains index hpoint⟩, ?_⟩
    have hvaluePositive : 0 < sequence index point := hvalue ▸ hmaximum index
    have hone := zeroExtendedNormalize_eq_one (domain index) (sequence index) point
      (hcontains index hpoint) hvaluePositive
    simpa only [normalized, hvalue, abs_one] using congrArg abs hone
  · intro index point hpoint
    exact zeroExtendedNormalize_contMDiffAt (domain index) (sequence index) (maximum index)
      (mem_interior_iff_mem_nhds.mp hpoint)
      ((hsmooth index).contMDiffAt (mem_interior_iff_mem_nhds.mp hpoint))
  · intro index point hpoint hinterior
    have hraw := hequation index point hpoint hinterior
    have hrawEquation : -data.laplacian (sequence index) point = coefficients.drift point *
        data.regularizedGradientNorm (sequence index) coefficients.regularizer point +
          coefficients.forcing point := by
      change data.laplacian (sequence index) point +
        (coefficients.drift point * data.regularizedGradientNorm (sequence index)
          coefficients.regularizer point + coefficients.forcing point) = 0 at hraw
      linarith
    exact zeroExtendedNormalize_regularized_equation_on data (domain index) (sequence index)
      coefficients.drift coefficients.regularizer coefficients.forcing (maximum index)
      (hsmooth index) (hmaximum index) hpoint hrawEquation
  · intro index point hpoint
    exact zeroExtendedNormalize_neumann_on data (domain index) (sequence index) (maximum index)
      (hsmooth index) point hpoint (hneumann index point hpoint)

end ScalarEquationCoefficients

end

end JSPPenrose
