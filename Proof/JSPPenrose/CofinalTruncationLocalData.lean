module

public import JSPPenrose.LocalNormalizedScalarEquation
public import JSPPenrose.CoordinateTruncationExhaustion

/-!
Cofinal containment of each compact set supplies simultaneous local data
for the normalized truncated functions. Every compact set uses its own
eventual threshold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem normalized_local_data_on_cofinal_compacts
    (data : SmoothInitialData M) (domain : ℕ → Set M) (sequence : ℕ → M → ℝ)
    (maximum : ℕ → ℝ) (hmaximum : ∀ index, 0 < maximum index)
    (coefficient regularizer forcing : M → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hregular : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point =
        data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1) :
    let normalized := fun index => zeroExtendedNormalize (domain index) (sequence index) (maximum index)
    let scale := fun index => (maximum index)⁻¹
    (∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (normalized index) point) ∧
    (∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (normalized index) point =
          data.regularizedLaplacianSource (normalized index) coefficient
            (fun other => scale index * regularizer other)
            (fun other => scale index * forcing other) point) ∧
    (∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (normalized index) point.val
          (data.boundaryUnitNormal.value point) = -scale index) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro compact hcompact
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint
    have hneighborhood := mem_interior_iff_mem_nhds.mp (hindex hpoint)
    exact zeroExtendedNormalize_contMDiffAt (domain index) (sequence index) (maximum index)
      hneighborhood ((hregular index).contMDiffAt hneighborhood)
  · intro compact hcompact
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint hinterior
    have hraw := hequation index point (hindex hpoint) hinterior
    exact zeroExtendedNormalize_regularized_equation_on data (domain index) (sequence index)
      coefficient regularizer forcing (maximum index) (hregular index) (hmaximum index)
      (hindex hpoint) hraw
  · intro compact hcompact
    filter_upwards [hcofinal compact hcompact] with index hindex
    intro point hpoint
    exact zeroExtendedNormalize_neumann_on data (domain index) (sequence index) (maximum index)
      (hregular index) point (hindex hpoint) (hneumann index point (hindex hpoint))

end

end JSPPenrose
