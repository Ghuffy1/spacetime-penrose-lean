import JSPPenrose.TurnLength

/-! The horizontal lower bound continues onto the short reflected interval. -/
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
variable [IsManifold (𝓡 2) ∞ S]
theorem past_seam (hr : L.RoomSize r) (hx : x.1 ∈ Icc (-1-r/2) 0)
    (v : ℝ × SurfacePoint) :
    L.γ x.2 v.2 ≤ C ^ 2 * stripNorm altered L.e.symm x v ^ 2 := by
  by_cases hh : -1 ≤ x.1
  · exact L.attached x ⟨hh,hx.2⟩ v
  have ht : x ∈ L.e.target :=
    L.box ⟨⟨by linarith only [hx.1,hr.width,hr.positive],hx.2.trans L.positive.le⟩,mem_univ _⟩
  have hn : (turn x).1 ∈ Icc (-1:ℝ) 0 := by
    constructor <;> simp only [turn] <;> linarith only [hh,hx.1,hr.small]
  have hm : L.e.symm x ∈ L.room r := by
    refine ⟨L.e.map_target ht,?_⟩
    rw [L.e.right_inv ht]
    constructor <;> linarith only [hh,hx.1,hr.positive]
  rw [← L.turn_length ht (L.attached_box hn) (hr.metric _ hm) v]
  exact L.attached (turn x) hn (-v.1,v.2)

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
