import JSPPenrose.ScaledStrip

/-! The rescaled band lies over the designated compact set and contains the entire reflected seam in its interior. -/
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

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SurfacePoint X]
    (j : X ≃ₘ⟮𝓡 2,𝓡 2⟯ S) (hk : 0 < κ) {y : ℝ × X}
    (hr : L.RoomSize r) (ho : L.room r ⊆ D.O)


theorem scaled_source : (L.scaled D j hk hr ho).e.source ⊆ (D.port false).source := fun _ hz => hz.1.1

theorem scaled_location : D.port false '' (L.scaled D j hk hr ho).band ⊆ V := by
  rintro _ ⟨z,hz,rfl⟩
  exact L.location ((L.scaled D j hk hr ho).mem_iff.mp hz).1.1.2

theorem scaled_forward : ContMDiffOn (𝓡∂ 3) 𝓟₃ ∞ (L.scaled D j hk hr ho).e (L.scaled D j hk hr ho).e.source := by
  intro z hz
  exact (((scale_forward j hk).contMDiffAt).comp z ((L.lifted_forward D).contMDiffAt
    ((L.lifted D).open_source.mem_nhds hz.1))).contMDiffWithinAt

theorem scaled_reverse : ContMDiffOn 𝓟₃ (𝓡∂ 3) ∞ (L.scaled D j hk hr ho).e.symm (L.scaled D j hk hr ho).e.target := by
  intro y hy
  exact (((L.lifted_back D).contMDiffAt ((L.lifted D).open_target.mem_nhds hy.2)).comp y
    (scale_back j hk y)).contMDiffWithinAt

theorem scaled_interior (hz : z ∈ closure (D.half false))
    (hx : z ∈ (L.lifted D).source) (ht : (L.lifted D z).1 ≤ 0) : z ∈ interior (L.scaled D j hk hr ho).band := by
  have he : z ∈ (L.scaled D j hk hr ho).e.source := ⟨hx,mem_univ _⟩
  have hw : ((L.scaled D j hk hr ho).e z).1 < (L.scaled D j hk hr ho).d := mul_lt_mul_of_pos_left (ht.trans_lt L.positive) hk
  exact (L.scaled D j hk hr ho).inner hz ((L.scaled D j hk hr ho).mem_iff.mpr ⟨he,((L.scaled D j hk hr ho).room _ hz he).le,hw.le⟩) hw

theorem scaled_outside [T2Space M] [CompactSpace S] (h : ExteriorSide U F) (hz : z ∈ closure (D.half false)) (ha : z ∉ interior (L.scaled D j hk hr ho).band) :
    D.port false z ∉ F := by
  intro hf
  have hx := D.half_source hz
  have hp := (D.port_closure_iff hx).mp hz
  have hsrc : D.port false z ∈ L.e.source := by
    by_cases hu : D.port false z ∈ U
    · exact L.cover ⟨hu,hf⟩
    exact ((L.frontier_iff h).mp ⟨hp,fun h => hu (interior_subset h)⟩).1
  exact ha (L.scaled_interior D j hk hr ho hz ⟨hx,hsrc⟩ ((L.trapped _ hsrc).mp hf))

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
