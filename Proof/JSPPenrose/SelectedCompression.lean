import JSPPenrose.ScaledBounds
import JSPPenrose.RemoteLength

/-! The selected pair admits a single compression strip with both length estimates and the corrected exterior match. -/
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

variable {c : ℝ≥0} (P : SelectedPair data B K b μ c)
    (h : SheetComponent P.region W) (D : MirrorCollar P.result W)
    {S : Type u} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
    [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    (L : SheetStrip data P.result W P.trapped K c P.κ S)
    {δ : ℝ} (hr : L.RoomSize δ) (ho : L.room δ ⊆ D.O)

namespace SelectedPair

include h hr ho in
theorem compression (hK : IsCompact K) (ht : Kᶜ ⊆ W)
    {T : ClosedSurface D.Double} (j : T.carrier ≃ₘ⟮𝓡 2,𝓡 2⟯ S) :
    ∃ A : CollarStrip (D.half false) T.carrier, SmoothMatch A (D.port false) ∧
      frontier (D.half false) ⊆ _root_.interior A.band ∧
      ∃ γ, HorizontalControl A (D.port false) D.doubled data γ c := by
  have hk := zero_lt_one.trans P.accuracy.scale
  refine ⟨L.scaled D j hk hr ho,L.scaled_match D j hk hr ho hK ht,
    L.scaled_seam D j hk hr ho (P.side h),L.scaledForm j,?_,fun _ hy =>
      L.scaled_attached D j hk hr ho hy,fun _ hy v => (L.scaled_original D j hk hr ho hy v).2,
    fun _ hy v => (L.scaled_original D j hk hr ho hy v).1,?_⟩
  · exact (show (0:ℝ) < c from zero_lt_one.trans P.accuracy.enlargement)
  intro z hz hn v
  apply P.remote_length h D hz _ v
  exact L.scaled_outside D j hk hr ho (P.side h) hz (fun hi => hn (interior_subset hi))

end SelectedPair

end JSPPenrose.FixedProfileJet.ExhaustionData
