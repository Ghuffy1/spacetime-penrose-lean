module

public import JSPPenrose.TruncatedScalarBounds

/-!
For an exhausting sequence of compact-domain solutions, fixed coordinate
estimates for the normalized large solutions imply a uniform bound for
the maxima on one fixed compact core. The proof selects a reindex whose
maxima diverge and applies the normalized-limit contradiction.

The coordinate estimates and existence of the compact-domain solutions
remain analytic hypotheses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem exists_reindex_tendsto_of_not_bddAbove (sequence : ℕ → ℝ)
    (hunbounded : ¬BddAbove (range sequence)) :
    ∃ indices : ℕ → ℕ, Tendsto indices atTop atTop ∧
      (∀ index, 1 ≤ sequence (indices index)) ∧
      Tendsto (fun index => sequence (indices index)) atTop atTop := by
  classical
  have hchoose (index : ℕ) :
      ∃ selected, index ≤ selected ∧ (index : ℝ) + 1 < sequence selected := by
    obtain ⟨value, ⟨selected, rfl⟩, hvalue⟩ := not_bddAbove_iff.mp hunbounded
      (max (∑ earlier ∈ Finset.range index, |sequence earlier|) ((index : ℝ) + 1))
    refine ⟨selected, ?_, (le_max_right _ _).trans_lt hvalue⟩
    by_contra hnot
    have hselected : selected < index := Nat.lt_of_not_ge hnot
    have hbound : sequence selected ≤ ∑ earlier ∈ Finset.range index, |sequence earlier| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (fun earlier _ => abs_nonneg (sequence earlier))
          (Finset.mem_range.mpr hselected))
    exact not_lt_of_ge hbound ((le_max_left _ _).trans_lt hvalue)
  choose indices hindicesLower hlarge using hchoose
  refine ⟨indices, tendsto_atTop_mono hindicesLower tendsto_id, ?_, ?_⟩
  · intro index
    have hindex : (0 : ℝ) ≤ index := Nat.cast_nonneg index
    linarith [hlarge index]
  · apply tendsto_atTop.2
    intro bound
    obtain ⟨index, hindex⟩ := exists_nat_gt bound
    filter_upwards [eventually_ge_atTop index] with selected hselected
    have hcast : (index : ℝ) ≤ selected := Nat.cast_le.mpr hselected
    linarith [hlarge selected]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_core_with_bounded_truncated_solution_sequences [T2Space M] [ConnectedSpace M]
    (coefficients : ScalarEquationCoefficients endChart data)
    (hdecay : endChart.HasRequiredDecay data) (hcoreNonempty : endChart.compactSet.Nonempty) :
    ∃ radius > (0 : ℝ), endChart.radius ≤ radius ∧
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
        ∀ {I : Type*} [Countable I] (centers : I → M) (region : I → Set SpatialPoint),
        (∀ patch, IsCompact (region patch)) → (∀ patch, Convex ℝ (region patch)) →
        (∀ patch, UniqueDiffOn ℝ (region patch)) →
        (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target) →
        (∀ point, ∃ patch, point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
          region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point)) →
        ∀ bound holder exponent : I → ℝ, (∀ patch, 0 < exponent patch) →
        (∀ patch, ∀ᶠ index in atTop,
          1 ≤ scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index) →
          let normalized := zeroExtendedNormalize (domain index) (sequence index)
            (scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index))
          let coordinate := normalized ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm
          ContDiffOn ℝ 2 coordinate (region patch) ∧
          (∀ point ∈ region patch, ‖scalarJetWithin (region patch) coordinate point‖ ≤ bound patch) ∧
          ∀ first ∈ region patch, ∀ second ∈ region patch,
            dist (fderivWithin ℝ (fderivWithin ℝ coordinate (region patch)) (region patch) first)
              (fderivWithin ℝ (fderivWithin ℝ coordinate (region patch)) (region patch) second) ≤
                holder patch * dist first second ^ exponent patch) →
        ∃ constant ≥ (1 : ℝ), ∀ index,
          scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index) ≤ constant := by
  obtain ⟨radius, hradius, hrend, hnoUnbounded⟩ :=
    coefficients.exists_core_excluding_unbounded_normalized_solutions hdecay hcoreNonempty
  refine ⟨radius, hradius, hrend, ?_⟩
  intro domain hdomain hcontains hcover sequence hsmooth houter hneumann hequation
    I _ centers region hcompact hconvex hunique htarget hcoordinates bound holder exponent hexponent hestimates
  have hbounded : BddAbove (range (fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ
      (sequence index))) := by
    by_contra hunbounded
    obtain ⟨indices, hindices, hlarge, hdiverges⟩ :=
      exists_reindex_tendsto_of_not_bddAbove
        (fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)) hunbounded
    refine hnoUnbounded (fun index => domain (indices index))
      (fun index => hdomain (indices index)) (fun index => hcontains (indices index))
      (fun point => hindices.eventually (hcover point))
      (fun index => sequence (indices index)) (fun index => hsmooth (indices index))
      (fun index => houter (indices index)) (fun index => hneumann (indices index))
      (fun index => hequation (indices index)) hlarge hdiverges
      centers region hcompact hconvex hunique htarget hcoordinates bound holder exponent hexponent ?_
    intro patch
    filter_upwards [hindices.eventually (hestimates patch)] with index hestimate
    exact hestimate (hlarge index)
  obtain ⟨constant, hconstant⟩ := hbounded
  refine ⟨max 1 constant, le_max_left _ _, ?_⟩
  intro index
  exact (hconstant (mem_range_self index)).trans (le_max_right _ _)

end ScalarEquationCoefficients

end

end JSPPenrose
