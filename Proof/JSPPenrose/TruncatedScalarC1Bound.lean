module

public import JSPPenrose.NormalizedTruncationData
public import JSPPenrose.CofinalTruncationLocalData
public import JSPPenrose.ActualScalarNormalizedContradiction

/-!
The local C1 estimates and weak maximum principle bound fixed-core
maxima for any cofinally exhausting sequence of classical truncated
solutions. Existence of those truncated solutions remains a hypothesis.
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

theorem exists_core_with_bounded_cofinal_truncated_solutions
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
        ∃ constant ≥ (1 : ℝ), ∀ index,
          scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index) ≤ constant := by
  obtain ⟨radius, hradius, hrend, tailBound, htailContinuous, _, htailDecay,
    hcoreCompact, hnormalizedData⟩ :=
    coefficients.exists_uniform_normalized_truncation_data hdecay hcoreNonempty
  obtain ⟨lift, hlift, _, _, _, hliftNeumann⟩ := data.exists_compact_neumann_lift endChart
  let : NoncompactSpace M := endChart.noncompactSpace_of_decay data hdecay
  refine ⟨radius, hradius, hrend, ?_⟩
  intro domain hdomain hcontains hcofinal sequence hsmooth houter hneumann hequation
  have hbounded : BddAbove (range (fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ
      (sequence index))) := by
    by_contra hunbounded
    obtain ⟨indices, hindices, hlarge, hdiverges⟩ := exists_reindex_tendsto_of_not_bddAbove
      (fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)) hunbounded
    let selectedDomain := domain ∘ indices
    let selectedSequence := sequence ∘ indices
    let maximum := fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (selectedSequence index)
    let normalized := fun index => zeroExtendedNormalize (selectedDomain index)
      (selectedSequence index) (maximum index)
    let scale := fun index => (maximum index)⁻¹
    have hselectedCofinal (compact : Set M) (hcompact : IsCompact compact) :
        ∀ᶠ index in atTop, compact ⊆ interior (selectedDomain index) :=
      hindices.eventually (hcofinal compact hcompact)
    have hselectedCover (point : M) : ∀ᶠ index in atTop,
        point ∈ interior (selectedDomain index) := by
      filter_upwards [hselectedCofinal {point} isCompact_singleton] with index hindex
      exact hindex (mem_singleton point)
    obtain ⟨hscalePositive, hscaleLimit, htail, hnormalization, _, _, _⟩ :=
      hnormalizedData selectedDomain (fun index => hdomain (indices index))
        (fun index => hcontains (indices index)) hselectedCover selectedSequence
        (fun index => hsmooth (indices index)) (fun index => houter (indices index))
        (fun index => hneumann (indices index)) (fun index => hequation (indices index))
        hlarge hdiverges
    have hmaximum (index : ℕ) : 0 < maximum index := zero_lt_one.trans_le (hlarge index)
    have hselectedEquation (index : ℕ) (point : M)
        (hpoint : point ∈ interior (selectedDomain index)) (hinterior : (𝓡∂ 3).IsInteriorPoint point) :
        -data.laplacian (selectedSequence index) point =
          data.regularizedLaplacianSource (selectedSequence index) coefficients.drift
            coefficients.regularizer coefficients.forcing point := by
      have h : data.laplacian (selectedSequence index) point +
          data.regularizedLaplacianSource (selectedSequence index) coefficients.drift
            coefficients.regularizer coefficients.forcing point = 0 :=
        hequation (indices index) point hpoint hinterior
      linarith
    obtain ⟨hregularCompact, hequationCompact, hneumannCompact⟩ :=
      normalized_local_data_on_cofinal_compacts data selectedDomain selectedSequence maximum
        hmaximum coefficients.drift coefficients.regularizer coefficients.forcing hselectedCofinal
        (fun index => hsmooth (indices index)) hselectedEquation
        (fun index => hneumann (indices index))
    refine no_compactly_normalized_scalar_exhaustion endChart data coefficients.drift
      coefficients.regularizer coefficients.forcing lift coefficients.drift_smooth
      coefficients.regularizer_smooth coefficients.forcing_smooth hlift
      (fun point => (coefficients.regularizer_pos point).ne') hliftNeumann
      selectedDomain normalized scale hselectedCofinal hscaleLimit ?_
      hregularCompact hequationCompact hneumannCompact tailBound htailContinuous ?_
      htailDecay (endChart.outerTail radius)ᶜ hcoreCompact ?_
    · apply Eventually.of_forall
      intro index
      exact ⟨by rw [abs_of_pos (hscalePositive index).1]; exact (hscalePositive index).2,
        (hscalePositive index).1.ne'⟩
    · intro compact _
      exact Eventually.of_forall fun index point _ => htail index point
    · exact Eventually.of_forall hnormalization
  obtain ⟨constant, hconstant⟩ := hbounded
  refine ⟨max 1 constant, le_max_left _ _, ?_⟩
  intro index
  exact (hconstant (mem_range_self index)).trans (le_max_right _ _)

end ScalarEquationCoefficients

end

end JSPPenrose
