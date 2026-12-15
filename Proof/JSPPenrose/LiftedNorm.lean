import JSPPenrose.TurnLength
import JSPPenrose.ScaledStrip

/-! Length identities for the original and doubled strip in lifted coordinates. -/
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

theorem lifted_norm (hx : x ∈ (L.lifted D).target) (v : ℝ × SurfacePoint) :
    stripNorm D.doubled (L.lifted D).symm x v = stripNorm altered L.e.symm x v :=
  strip_norm_transport (f:=L.e.symm) (g:=(D.port false).symm)
    ((L.backward.contMDiffAt (L.e.open_target.mem_nhds hx.1)).mdifferentiableAt (by simp))
    ((D.port_back_at hx.2).mdifferentiableAt (by simp)) (D.original.metric _ hx.2) v

theorem lifted_agrees (hx : x ∈ (L.lifted D).target) :
    D.port false ∘ (L.lifted D).symm =ᶠ[𝓝 x] L.e.symm := by
  filter_upwards [(L.lifted D).open_target.eventually_mem hx] with z hz
  exact (D.port false).right_inv hz.2

theorem scaled_norm (hy : y ∈ (L.scaled D j hk hr ho).e.target) (v : ℝ × SurfacePoint) :
    stripNorm D.doubled (L.scaled D j hk hr ho).e.symm y v =
      stripNorm altered L.e.symm ((stripScale j hk).symm y) (scaleVector j κ y v) := by
  have hc := ((L.lifted_back D).contMDiffAt
    ((L.lifted D).open_target.mem_nhds hy.2)).mdifferentiableAt (by simp)
  exact (scale_norm j hk D.doubled (y:=y) (f:=(L.lifted D).symm) hc v).trans
    (L.lifted_norm D hy.2 _)

theorem scaled_target_norm (hy : y ∈ (L.scaled D j hk hr ho).e.target) (v : ℝ × SurfacePoint) :
    stripNorm data (D.port false ∘ (L.scaled D j hk hr ho).e.symm) y v =
      stripNorm data L.e.symm ((stripScale j hk).symm y) (scaleVector j κ y v) := by
  have he : D.port false ∘ (L.scaled D j hk hr ho).e.symm =ᶠ[𝓝 y] L.e.symm ∘ (stripScale j hk).symm :=
    (L.lifted_agrees D hy.2).comp_tendsto (stripScale j hk).symm.continuous.continuousAt
  rw [stripNorm_local he]
  exact scale_norm j hk data ((L.backward.contMDiffAt
    (L.e.open_target.mem_nhds hy.2.1)).mdifferentiableAt (by simp)) v

end SheetStrip

end JSPPenrose.FixedProfileJet.ExhaustionData
