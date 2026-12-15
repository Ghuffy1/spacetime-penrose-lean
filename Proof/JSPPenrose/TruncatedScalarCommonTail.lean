module

public import JSPPenrose.TruncatedScalarC1Bound

/-!
The fixed-core bound and exterior comparison give a single continuous
decaying bound for the whole cofinal family of truncated solutions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [ConnectedSpace M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_common_tail_for_cofinal_truncated_solutions
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
      ∀ domain : ℕ → Set M, (∀ index, IsCompact (domain index)) →
        (∀ index, (endChart.outerTail radius)ᶜ ⊆ domain index) →
        (∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
          compact ⊆ interior (domain index)) →
        ∀ sequence : ℕ → M → ℝ,
        (∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index)) →
        (∀ index point, point ∈ domain index → point ∉ interior (domain index) → sequence index point = 0) →
        (∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
          mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1) →
        (∀ index point, point ∈ interior (domain index) → (𝓡∂ 3).IsInteriorPoint point →
          data.laplacian (sequence index) point + data.regularizedLaplacianSource (sequence index)
            coefficients.drift coefficients.regularizer coefficients.forcing point = 0) →
        ∃ tailBound : M → ℝ, Continuous tailBound ∧
          (∀ point, 0 ≤ tailBound point) ∧ Tendsto tailBound (cocompact M) (𝓝 0) ∧
          ∀ index point, point ∈ domain index → |sequence index point| ≤ tailBound point := by
  obtain ⟨radius, hradius, hrend, barrier, hbarrier, hpositive,
    _, hbarrierLimit, hcoreCompact, constant, hconstant, hestimate⟩ :=
    coefficients.exists_uniform_core_tail_bound_on hdecay hcoreNonempty
  obtain ⟨lift, hlift, _, _, _, hliftNeumann⟩ := data.exists_compact_neumann_lift endChart
  let : NoncompactSpace M := endChart.noncompactSpace_of_decay data hdecay
  refine ⟨radius, hradius, hrend, ?_⟩
  intro domain hdomain hcontains hcofinal sequence hsmooth houter hneumann hequation
  let maximum := fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)
  have hbounds (index : ℕ) : ∃ point ∈ (endChart.outerTail radius)ᶜ,
      sequence index point = maximum index ∧
      ∀ other ∈ domain index, 0 ≤ sequence index other ∧
        sequence index other ≤ constant * (1 + maximum index) * barrier other := by
    obtain ⟨point, hpoint, hmaximal, _, hbound⟩ := hestimate (domain index) (hdomain index)
      (hcontains index) (sequence index) (hsmooth index) (houter index) (by
        intro boundary hboundary
        rw [hneumann index boundary hboundary]
        norm_num) (hequation index)
    have hvalue : maximum index = sequence index point :=
      scalarCoreMaximum_eq_of_isMaxOn _ _ hpoint hmaximal
    exact ⟨point, hpoint, hvalue.symm, by simpa only [hvalue] using hbound⟩
  have hbounded : BddAbove (range maximum) := by
    by_contra hunbounded
    obtain ⟨indices, hindices, hlarge, hdiverges⟩ :=
      exists_reindex_tendsto_of_not_bddAbove maximum hunbounded
    let selectedDomain := domain ∘ indices
    let selectedSequence := sequence ∘ indices
    let selectedMaximum := maximum ∘ indices
    let normalized := fun index => zeroExtendedNormalize (selectedDomain index)
      (selectedSequence index) (selectedMaximum index)
    let scale := fun index => (selectedMaximum index)⁻¹
    have hselectedCofinal (compact : Set M) (hcompact : IsCompact compact) :
        ∀ᶠ index in atTop, compact ⊆ interior (selectedDomain index) :=
      hindices.eventually (hcofinal compact hcompact)
    have hmaximum (index : ℕ) : 0 < selectedMaximum index :=
      zero_lt_one.trans_le (hlarge index)
    have hscalePositive (index : ℕ) : 0 < scale index ∧ scale index ≤ 1 :=
      ⟨inv_pos.mpr (hmaximum index), inv_le_one_of_one_le₀ (hlarge index)⟩
    have hscaleLimit : Tendsto scale atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hdiverges
    have htail (index : ℕ) (point : M) :
        |normalized index point| ≤ 2 * constant * barrier point := by
      obtain ⟨_, _, _, hbound⟩ := hbounds (indices index)
      exact zeroExtendedNormalize_abs_le (selectedDomain index) (selectedSequence index)
        barrier (selectedMaximum index) constant (hlarge index) hconstant.le
        (fun other => (hpositive other).1.le) hbound point
    have hnormalization (index : ℕ) :
        ∃ point ∈ (endChart.outerTail radius)ᶜ ∩ selectedDomain index,
          |normalized index point| = 1 := by
      obtain ⟨point, hpoint, hvalue, _⟩ := hbounds (indices index)
      refine ⟨point, ⟨hpoint, hcontains (indices index) hpoint⟩, ?_⟩
      have hvalueSelected : selectedMaximum index = selectedSequence index point := hvalue.symm
      have hvaluePositive : 0 < selectedSequence index point := by
        rw [← hvalueSelected]
        exact hmaximum index
      change |zeroExtendedNormalize (selectedDomain index) (selectedSequence index)
        (selectedMaximum index) point| = 1
      rw [hvalueSelected]
      simpa only [abs_one] using congrArg abs
        (zeroExtendedNormalize_eq_one (selectedDomain index) (selectedSequence index) point
          (hcontains (indices index) hpoint) hvaluePositive)
    have hselectedEquation (index : ℕ) (point : M)
        (hpoint : point ∈ interior (selectedDomain index))
        (hinterior : (𝓡∂ 3).IsInteriorPoint point) :
        -data.laplacian (selectedSequence index) point =
          data.regularizedLaplacianSource (selectedSequence index) coefficients.drift
            coefficients.regularizer coefficients.forcing point := by
      have h : data.laplacian (selectedSequence index) point +
          data.regularizedLaplacianSource (selectedSequence index) coefficients.drift
            coefficients.regularizer coefficients.forcing point = 0 :=
        hequation (indices index) point hpoint hinterior
      linarith
    obtain ⟨hregularCompact, hequationCompact, hneumannCompact⟩ :=
      normalized_local_data_on_cofinal_compacts data selectedDomain selectedSequence selectedMaximum
        hmaximum coefficients.drift coefficients.regularizer coefficients.forcing hselectedCofinal
        (fun index => hsmooth (indices index)) hselectedEquation
        (fun index => hneumann (indices index))
    refine no_compactly_normalized_scalar_exhaustion endChart data coefficients.drift
      coefficients.regularizer coefficients.forcing lift coefficients.drift_smooth
      coefficients.regularizer_smooth coefficients.forcing_smooth hlift
      (fun point => (coefficients.regularizer_pos point).ne') hliftNeumann
      selectedDomain normalized scale hselectedCofinal hscaleLimit ?_
      hregularCompact hequationCompact hneumannCompact (fun point => 2 * constant * barrier point)
      (continuous_const.mul hbarrier.continuous) ?_
      (normalized_common_tail_tends_zero barrier constant hbarrierLimit)
      (endChart.outerTail radius)ᶜ hcoreCompact ?_
    · apply Eventually.of_forall
      intro index
      exact ⟨by rw [abs_of_pos (hscalePositive index).1]; exact (hscalePositive index).2,
        (hscalePositive index).1.ne'⟩
    · intro compact _
      exact Eventually.of_forall fun index point _ => htail index point
    · exact Eventually.of_forall hnormalization
  obtain ⟨coreBound, hcoreBound⟩ := hbounded
  let totalBound := max 1 coreBound
  let tailBound := fun point => constant * (1 + totalBound) * barrier point
  have htotalBound : 1 ≤ totalBound := le_max_left _ _
  refine ⟨tailBound, continuous_const.mul hbarrier.continuous, ?_, ?_, ?_⟩
  · intro point
    exact mul_nonneg (mul_nonneg hconstant.le (by linarith)) (hpositive point).1.le
  · simpa only [mul_zero] using hbarrierLimit.const_mul (constant * (1 + totalBound))
  · intro index point hpoint
    obtain ⟨_, _, _, hbound⟩ := hbounds index
    have hmax : maximum index ≤ totalBound :=
      (hcoreBound (mem_range_self index)).trans (le_max_right _ _)
    rw [abs_of_nonneg (hbound point hpoint).1]
    exact (hbound point hpoint).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hconstant.le)
        (hpositive point).1.le)

end ScalarEquationCoefficients

end

end JSPPenrose
