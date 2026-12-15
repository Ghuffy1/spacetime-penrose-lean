module

public import JSPPenrose.ExhaustionNormalizedLimit
public import JSPPenrose.LocalNormalizedScalarEquation

/-!
The fixed-core maximum and the exterior comparison give a common
decaying bound for normalized truncated solutions. Divergence of the
core maxima is incompatible with the stated eventual coordinate estimates.
Existence of the solutions and the coordinate estimates remain separate
analytic obligations.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

def scalarCoreMaximum {X : Type*} (core : Set X) (function : X → ℝ) : ℝ :=
  sSup (function '' core)

theorem scalarCoreMaximum_eq_of_isMaxOn {X : Type*} (core : Set X) (function : X → ℝ)
    {point : X} (hpoint : point ∈ core) (hmaximum : IsMaxOn function core point) :
    scalarCoreMaximum core function = function point := by
  exact (hmaximum.isLUB hpoint).csSup_eq ⟨function point, point, hpoint, rfl⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace ScalarEquationCoefficients

variable {endChart : AsymptoticEnd M} {data : SmoothInitialData M}

theorem exists_core_excluding_unbounded_normalized_solutions [T2Space M] [ConnectedSpace M]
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
        (∀ index, 1 ≤ scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)) →
        Tendsto (fun index => scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)) atTop atTop →
        ∀ {I : Type*} [Countable I] (centers : I → M) (region : I → Set SpatialPoint),
        (∀ patch, IsCompact (region patch)) → (∀ patch, Convex ℝ (region patch)) →
        (∀ patch, UniqueDiffOn ℝ (region patch)) →
        (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target) →
        (∀ point, ∃ patch, point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
          region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point)) →
        ∀ bound holder exponent : I → ℝ, (∀ patch, 0 < exponent patch) →
        (∀ patch, ∀ᶠ index in atTop,
          let normalized := zeroExtendedNormalize (domain index) (sequence index)
            (scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index))
          let coordinate := normalized ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm
          ContDiffOn ℝ 2 coordinate (region patch) ∧
          (∀ point ∈ region patch, ‖scalarJetWithin (region patch) coordinate point‖ ≤ bound patch) ∧
          ∀ first ∈ region patch, ∀ second ∈ region patch,
            dist (fderivWithin ℝ (fderivWithin ℝ coordinate (region patch)) (region patch) first)
              (fderivWithin ℝ (fderivWithin ℝ coordinate (region patch)) (region patch) second) ≤
                holder patch * dist first second ^ exponent patch) → False := by
  obtain ⟨radius, hradius, hrend, barrier, hbarrier, hpositive, _, hbarrierLimit,
    hcoreCompact, constant, hconstant, hestimate⟩ := coefficients.exists_uniform_core_tail_bound_on hdecay hcoreNonempty
  refine ⟨radius, hradius, hrend, ?_⟩
  intro domain hdomain hcontains hcover sequence hsmooth houter hneumann hequation hlarge hdiverges
    I _ centers region hcompact hconvex hunique htarget hcoordinates bound holder exponent hexponent hestimates
  let maximum (index : ℕ) := scalarCoreMaximum (endChart.outerTail radius)ᶜ (sequence index)
  let normalized (index : ℕ) := zeroExtendedNormalize (domain index) (sequence index) (maximum index)
  have hmaximum (index : ℕ) : 0 < maximum index := zero_lt_one.trans_le (hlarge index)
  have hbounds (index : ℕ) : ∃ point ∈ (endChart.outerTail radius)ᶜ,
      sequence index point = maximum index ∧
      ∀ other ∈ domain index, 0 ≤ sequence index other ∧
        sequence index other ≤ constant * (1 + maximum index) * barrier other := by
    obtain ⟨point, hpoint, hmax, _, hbound⟩ := hestimate (domain index) (hdomain index) (hcontains index)
      (sequence index) (hsmooth index) (houter index) (by
        intro point hpoint
        rw [hneumann index point hpoint]
        norm_num) (hequation index)
    have hequal : maximum index = sequence index point := scalarCoreMaximum_eq_of_isMaxOn _ _ hpoint hmax
    exact ⟨point, hpoint, hequal.symm, by simpa only [hequal] using hbound⟩
  have hnormalized : ∀ index, ∃ point ∈ (endChart.outerTail radius)ᶜ, |normalized index point| = 1 := by
    intro index
    obtain ⟨point, hpoint, hvalue, _⟩ := hbounds index
    refine ⟨point, hpoint, ?_⟩
    have hvaluePositive : 0 < sequence index point := hvalue ▸ hmaximum index
    have hone := zeroExtendedNormalize_eq_one (domain index) (sequence index) point
      (hcontains index hpoint) hvaluePositive
    simpa only [normalized, hvalue, abs_one] using congrArg abs hone
  have htail : ∀ point, ∀ᶠ index in atTop, |normalized index point| ≤ 2 * constant * barrier point := by
    intro point
    apply Eventually.of_forall
    intro index
    obtain ⟨_, _, _, hbound⟩ := hbounds index
    exact zeroExtendedNormalize_abs_le (domain index) (sequence index) barrier (maximum index) constant
      (hlarge index) hconstant.le (fun other => (hpositive other).1.le) hbound point
  have hequation' : ∀ index point, point ∈ interior (domain index) → (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point = coefficients.drift point *
        data.regularizedGradientNorm (sequence index) coefficients.regularizer point + coefficients.forcing point := by
    intro index point hpoint hinterior
    have h := hequation index point hpoint hinterior
    change data.laplacian (sequence index) point +
      (coefficients.drift point * data.regularizedGradientNorm (sequence index) coefficients.regularizer point +
        coefficients.forcing point) = 0 at h
    linarith
  let : NoncompactSpace M := endChart.noncompactSpace_of_decay data hdecay
  exact no_normalized_sequence_of_eventual_coordinate_bounds data centers region hcompact hconvex hunique
    htarget hcoordinates normalized bound holder exponent hexponent hestimates
    (fun index => (maximum index)⁻¹) (tendsto_inv_atTop_zero.comp hdiverges)
    coefficients.drift coefficients.regularizer coefficients.forcing coefficients.drift_smooth.continuous
    (zeroExtendedNormalize_eventual_equation data domain sequence maximum coefficients.drift
      coefficients.regularizer coefficients.forcing hsmooth hmaximum hcover hequation')
    (zeroExtendedNormalize_eventual_neumann data domain sequence maximum hsmooth hcover hneumann)
    (fun point => 2 * constant * barrier point) htail
    (normalized_common_tail_tends_zero barrier constant hbarrierLimit)
    (endChart.outerTail radius)ᶜ hcoreCompact hnormalized

end ScalarEquationCoefficients

end

end JSPPenrose
