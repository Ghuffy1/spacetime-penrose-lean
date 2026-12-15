import JSPPenrose.AMOuterSheet
import JSPPenrose.AMOuterMinRegular

/-! A compact minimizing phase separated from the boundary has a regular global sublevel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open SmoothWindow
variable [SigmaCompactSpace M]

theorem free_rep (h : Optimal D E)
    (hs : surface D E ⊆ (𝓡∂ 3).interior M) : E =ᵐ[D.volume] phase D E := by
  filter_upwards [ae_binary D h.1,ae_phase D (surface_closed D E).measurableSet]
    with p hp ht
  refine ⟨hp.1,fun h' => Classical.byContradiction fun he => ?_⟩
  have hv : p ∈ surface D E := ⟨h',hp.2 he⟩
  obtain ⟨f,hf⟩ := h.interface (hs hv) hv
  obtain ⟨U,hU,hu⟩ := hf.negligible
  exact (ht hv U hU).ne' hu

theorem phase_front (h : Optimal D E)
    (hs : surface D E ⊆ (𝓡∂ 3).interior M) : frontier (phase D E) = surface D E := by
  apply Subset.antisymm
  · intro p hp
    refine ⟨(phase_closed D E).frontier_subset hp,Classical.byContradiction fun hn => ?_⟩
    apply hp.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((phase_closed D Eᶜ).isOpen_compl.mem_nhds hn)
      (fun q hq => (phase_or D h.1 q).resolve_right hq))
  intro p hp
  obtain ⟨f,hf⟩ := h.interface (hs hp) hp
  exact (local_sublevel_mem_closure_interior_and_frontier D (hs hp) hf.zero hf.regular
    (hf.sides.mono fun z hz => ⟨hf.smooth z,hz.1⟩)).2

theorem phase_cut (h : Optimal D E) (hs : surface D E ⊆ (𝓡∂ 3).interior M)
    (hc : IsCompact (phase D E)) :
    ∃ f, Cut f ∧ (∀ p, f p ≤ 0 ↔ p ∈ phase D E) ∧ (∀ p, 0 ≤ f p ↔ p ∈ phase D Eᶜ) := by
  have hfront := phase_front h hs
  have hi : frontier (phase D E) ⊆ (𝓡∂ 3).interior M := hfront.subset.trans hs
  have ha : AtFront (phase D E) := by
    intro p hp
    obtain ⟨f,hf⟩ := h.interface (hi hp) (hfront.subset hp)
    exact ⟨f,defines_of_side D (hi hp) hf.smooth hf.regular
      (hf.sides.mono fun _ hy => hy.1)⟩
  obtain ⟨f,hf,he⟩ := exists_cut hc hi ha
  have hm (p : M) : f p ≤ 0 ↔ p ∈ phase D E := Set.ext_iff.mp he p
  have hz := (hf.front D).1
  rw [he,hfront] at hz
  refine ⟨f,hf,hm,fun p => ⟨fun hp => ?_,fun hp => ?_⟩⟩
  · rcases hp.eq_or_lt with hp|hp
    · exact (show p ∈ surface D E from hz.symm.subset hp.symm).2
    exact (phase_or D h.1 p).resolve_left (mt (hm p).mpr hp.not_ge)
  by_cases h' : f p ≤ 0
  · exact (show f p = 0 from hz.subset ⟨(hm p).mp h',hp⟩).ge
  exact le_of_not_ge h'

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
