module

public import JSPPenrose.IntrinsicPoincare
public import JSPPenrose.IntrinsicH1Compactness

/-!
Linear weak solvability on the actual relatively open truncations of
the asymptotic end. Compactness is supplied by the finite analytic chart
construction, and the Poincare estimate follows from the intrinsic
gradient kernel. The conclusion retains no analytic compactness or
Poincare hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance truncationResolventMeasurableSpace : MeasurableSpace M := borel M
local instance truncationResolventBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_actual_truncation_resolvent
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M)
    (hdecay : endChart.HasRequiredDecay data) (hcore : endChart.compactSet.Nonempty)
    (radius : ℝ) (hradius : endChart.radius ≤ radius) :
    ∃ hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)),
      ∃ constant : ℝ, 0 < constant ∧
        ∃ resolvent : Lp ℝ 2 data.volume →L[ℝ]
          IntrinsicH1 data (interior (endChart.outerTail radius)ᶜ) hcompact,
          IsCompactOperator resolvent ∧
          (∀ source test, dirichletForm data hcompact (resolvent source) test =
            inner ℝ source (valueMap data hcompact test)) ∧
          (∀ source function, (∀ test, dirichletForm data hcompact function test =
            inner ℝ source (valueMap data hcompact test)) → function = resolvent source) ∧
          ∀ source, ‖resolvent source‖ ≤ (constant + 1) * ‖source‖ := by
  have hcompact : IsCompact (closure (interior (endChart.outerTail radius)ᶜ)) :=
    (endChart.isCompact_compl_outerTail data hdecay hcore hradius).of_isClosed_subset
      isClosed_closure (closure_minimal interior_subset (endChart.outerTail_isOpen hradius).isClosed_compl)
  exact ⟨hcompact, exists_compact_variational_resolvent_on_actual_truncation
    data endChart hdecay hcore radius hradius hcompact
      (isCompactOperator_valueMap endChart data hcompact)⟩

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
