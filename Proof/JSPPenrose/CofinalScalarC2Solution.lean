module

public import JSPPenrose.BoundaryScalarBootstrapData

/-!
The scalar coefficients constructed from the original data give a decaying
C2 solution from any cofinal family of classical truncated solutions.
The existing C1 exhaustion theorem supplies the common tail and weak PDE.
Boundary regularity then upgrades that same limit to C2.

Existence of the truncated solutions is still a hypothesis.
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

theorem exists_decaying_C2_solution_of_cofinal_classical_truncated_solutions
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
        ∃ limit : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 limit ∧
          (∀ point : BoundaryPoint M,
            mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
          Tendsto limit (cocompact M) (𝓝 0) ∧
          LocalScalarWeakEquations data limit coefficients.drift coefficients.regularizer coefficients.forcing ∧
          (∀ point, (𝓡∂ 3).IsInteriorPoint point →
            -data.laplacian limit point = data.regularizedLaplacianSource limit
              coefficients.drift coefficients.regularizer coefficients.forcing point) ∧
          ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧
            TendstoLocallyUniformly
              (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
              limit atTop ∧
            ∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
              atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point)) := by
  obtain ⟨radius, hradius, hrend, hlimit⟩ :=
    coefficients.exists_decaying_C1_weak_limit_of_cofinal_classical_truncated_solutions hdecay hcoreNonempty
  obtain ⟨lift, hlift, _, _, _, hliftNeumann⟩ := data.exists_compact_neumann_lift endChart
  refine ⟨radius, hradius, hrend, ?_⟩
  intro domain hdomain hcontains hcofinal sequence hregular houter hneumann hequation
  obtain ⟨limit, hregularity, hnormal, hdecayLimit, hweak, subsequence, hsubsequence,
      hlocal, hderivatives⟩ :=
    hlimit domain hdomain hcontains hcofinal sequence hregular houter hneumann hequation
  obtain ⟨hC2, hpointwise⟩ := LocalScalarWeakEquations.classical_of_C1
    data limit coefficients.drift coefficients.regularizer coefficients.forcing lift hregularity
    coefficients.drift_smooth coefficients.regularizer_smooth coefficients.forcing_smooth hlift
    coefficients.regularizer_pos hliftNeumann hweak
  exact ⟨limit, hC2, hnormal, hdecayLimit, hweak, hpointwise,
    subsequence, hsubsequence, hlocal, hderivatives⟩

end ScalarEquationCoefficients

end

end JSPPenrose
