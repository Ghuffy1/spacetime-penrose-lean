import JSPPenrose.SmoothWindowCut
import JSPPenrose.CompactEnclosingPerturbation

/-! Regular sublevels have actual embedded frontiers, possibly empty. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


universe u
open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M} {f : M → ℝ} {p : M}
    {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {H A K V W U : Set M} {σ : HorizonSign} {k a b μ χ η ε Δ cap C κ : ℝ}

open NormalCollarData EmbeddedSurface EmbeddedSurface.UnitNormalField

variable [T2Space M]

open TopologicalSpace

variable {D E Z T G : Set M} {s t : ℝ}


open Function SmoothInitialData
namespace SmoothWindow
variable {c : SmoothCoordinateChart M} {g : M → ℝ}

variable {u v j : M → ℝ}


def body (f : M → ℝ) := {p | f p ≤ 0}

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem Cut.zero_compact (h : Cut f) : IsCompact {p | f p = 0} :=
  h.compact.of_isClosed_subset (isClosed_eq h.smooth.continuous continuous_const)
    (fun _ hp => (show _ = (0:ℝ) from hp).le)

variable [SigmaCompactSpace M]

theorem Cut.front (h : Cut f) (data : SmoothInitialData M) :
    frontier (body f) = {p | f p = 0} ∧ closure (_root_.interior (body f)) = body f :=
  regular_sublevel_region data h.smooth h.regular h.interior

theorem Cut.inside (h : Cut f) (data : SmoothInitialData M) :
    _root_.interior (body f) = {p | f p < 0} := by
  ext p
  constructor
  · intro hp
    refine lt_of_le_of_ne (show f p ≤ 0 from interior_subset hp) ?_
    intro he
    exact (((h.front data).1.symm.subset (show p ∈ {p | f p = 0} from he))).2 hp
  intro hp
  exact ((isOpen_lt h.smooth.continuous continuous_const).subset_interior_iff.mpr
    (show {p | f p < 0} ⊆ body f from fun _ hp => (show _ < (0:ℝ) from hp).le)) hp

theorem Cut.search_front [ConnectedSpace M] [NoncompactSpace M]
    (h : Cut f) (data : SmoothInitialData M) : SmoothSearchFront (body f) := by
  obtain ⟨hb,hr⟩ := h.front data
  rcases (frontier (body f)).eq_empty_or_nonempty with he|he
  · refine Or.inl ((frontier_eq_empty_iff.mp he).resolve_right fun hu => ?_)
    exact noncompact_univ M (hu ▸ (show IsCompact (body f) from h.compact))
  let S := RegularLevelSurface.closedSurface f h.smooth h.interior h.regular h.zero_compact
  have hf : frontier (body f) = S.carrier := hb
  have hn : Nonempty S.carrier := (hf ▸ he).to_subtype
  exact Or.inr ⟨hr,S.carrier,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    hn,S.embedded,hf.trans S.range_embedded.symm⟩

end SmoothWindow

end JSPPenrose.FixedProfileJet.ExhaustionData
