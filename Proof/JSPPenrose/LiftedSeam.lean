import JSPPenrose.SelectedDouble

/-! Normal strip coordinates on the double and the exact cut at time minus one. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior RestCorrection
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    {p : M} {x : ℝ × S}
local notation "𝓟₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)

variable {U F V K O U' V' F' : Set M} {C κ d : ℝ}
    {altered : SmoothInitialData M} {r : ℝ} {e : OpenPartialHomeomorph M (ℝ × S)}

variable (L : SheetStrip data altered U F V C κ S)

variable {W : Set M} {q : M}


namespace SheetStrip
variable (D : MirrorCollar altered U) {z : D.Double}

def lifted : OpenPartialHomeomorph D.Double (ℝ × S) := (D.port false).trans L.e

theorem lifted_forward :
    ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ (L.lifted D) (L.lifted D).source := by
  intro z hz
  exact (((L.forward.contMDiffAt (L.e.open_source.mem_nhds hz.2)).comp z
    (D.port_at hz.1))).contMDiffWithinAt

theorem lifted_back :
    ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ (L.lifted D).symm (L.lifted D).target := by
  intro x hx
  exact ((D.port_back_at hx.2).comp x
    (L.backward.contMDiffAt (L.e.open_target.mem_nhds hx.1))).contMDiffWithinAt

theorem lifted_closure (hz : z ∈ (L.lifted D).source) :
    z ∈ closure (D.half false) ↔ -1 ≤ (L.lifted D z).1 :=
  (D.port_closure_iff hz.1).trans (L.closure_time hz.2)

theorem lifted_side (hz : z ∈ (L.lifted D).source) :
    z ∈ D.half false ↔ -1 < (L.lifted D z).1 :=
  (D.port_side_iff hz.1).trans (L.region _ hz.2)

theorem lifted_attached (hx : x.1 ∈ Icc (-1:ℝ) 0) : x ∈ (L.lifted D).target := by
  have ht := L.attached_box hx
  have hc : L.e.symm x ∈ closure U := (L.closure_time (L.e.map_target ht)).mpr
    (by rw [L.e.right_inv ht]; exact hx.1)
  refine ⟨ht,?_⟩
  by_cases hu : L.e.symm x ∈ U
  · exact Or.inl hu
  exact Or.inr (D.front ⟨hc,fun h => hu (interior_subset h)⟩)

variable [T2Space M] [CompactSpace S]

theorem lifted_frontier (h : ExteriorSide U F) :
    z ∈ frontier (D.half false) ↔ z ∈ (L.lifted D).source ∧ (L.lifted D z).1 = -1 := by
  constructor
  · intro hz
    obtain ⟨hx,he⟩ := (L.frontier_iff h).mp (D.port_fixed hz)
    exact ⟨⟨D.half_source (frontier_subset_closure hz),hx⟩,he⟩
  rintro ⟨hz,he⟩
  exact (D.port_frontier_iff hz.1).mpr ((L.frontier_iff h).mpr ⟨hz.2,he⟩)

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
