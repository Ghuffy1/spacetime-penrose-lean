import JSPPenrose.ScaledZone
import JSPPenrose.ClosedPortImage

/-! The rescaled compression strip matches the exterior, with the entire seam in its interior. -/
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

theorem scaled_match [T2Space M] (hv : IsCompact V) (hu : Vᶜ ⊆ U) :
    SmoothMatch (L.scaled D j hk hr ho) (D.port false) :=
  ⟨D.exterior_match (L.scaled D j hk hr ho) hv hu (L.scaled_source D j hk hr ho)
    (L.scaled_location D j hk hr ho),L.scaled_forward D j hk hr ho,
    L.scaled_reverse D j hk hr ho,D.port_smooth false,D.port_back false,
    fun _ hz => D.inside ((D.port false).map_source hz)⟩

theorem scaled_seam [T2Space M] [CompactSpace S] (h : ExteriorSide U F) :
    frontier (D.half false) ⊆ interior (L.scaled D j hk hr ho).band := by
  intro z hz
  obtain ⟨he,ht⟩ := (L.lifted_frontier D h).mp hz
  exact L.scaled_interior D j hk hr ho (frontier_subset_closure hz) he
    (ht.trans_le (by norm_num))

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
