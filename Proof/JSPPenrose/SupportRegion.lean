import JSPPenrose.SupportMaximum

/-! The largest closed subset with bounded expansion inside a fixed closed search set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

def supportRegion (data : SmoothInitialData M) (s k : ℝ) (K : Set M) :=
  closure {p | ∃ D ⊆ K, IsClosed D ∧ ExpansionBound data s k D ∧ p ∈ D}

theorem supportRegion_closed (data : SmoothInitialData M) (s k : ℝ) (K : Set M) :
    IsClosed (supportRegion data s k K) := isClosed_closure

theorem supportRegion_subset (data : SmoothInitialData M) (s k : ℝ) (hK : IsClosed K) :
    supportRegion data s k K ⊆ K :=
  closure_minimal (fun _ ⟨_,hi,_,_,hp⟩ => hi hp) hK

theorem ExpansionBound.subset_region (h : ExpansionBound data s k D)
    (hc : IsClosed D) (hi : D ⊆ K) : D ⊆ supportRegion data s k K :=
  fun _ hp => subset_closure ⟨D,hi,hc,h,hp⟩

theorem supportRegion_mono (data : SmoothInitialData M) (s : ℝ) (K : Set M) :
    Monotone (fun k => supportRegion data s k K) := by
  intro a b hab
  exact closure_mono fun _ ⟨D,hi,hc,h,hp⟩ => ⟨D,hi,hc,h.mono_level hab,hp⟩

theorem supportRegion_bound (data : SmoothInitialData M) (s k : ℝ) (K : Set M) :
    ExpansionBound data s k (supportRegion data s k K) := by
  by_contra hn
  obtain ⟨b,hb,B,hx,a,ha,hsep⟩ := barrier_of_violation hn
  let V := ball B.x B.r ∩ B.φ ⁻¹' Ioi a
  have hV : V ∈ 𝓝 (B.c.chart (B.c.chart.symm B.x)) := by
    have hx' := mem_closedBall_self B.positive.le (x:=B.x)
    rw [B.c.chart.right_inv (B.inside hx')]
    exact inter_mem (ball_mem_nhds B.x B.positive)
      ((B.smooth _ hx').continuousAt.preimage_mem_nhds (Ioi_mem_nhds ha))
  have hq := B.c.chart.map_target (B.inside (mem_closedBall_self B.positive.le))
  have hU := inter_mem (B.c.chart.open_source.mem_nhds hq)
    ((B.c.chart.continuousAt hq).preimage_mem_nhds hV)
  obtain ⟨p,⟨hp,hball,hval⟩,D,hi,hc,h,hd⟩ := mem_closure_iff_nhds.mp hx _ hU
  have hex := B.avoids hc (h.mono_level hb.le)
    (fun z hz hu => (hsep z hz (h.subset_region hc hi hu)).le)
    (w:=B.c.chart p) (ball_subset_closedBall hball) (by rwa [B.c.chart.left_inv hp])
  exact (show a < B.φ (B.c.chart p) from hval).not_ge hex

end JSPPenrose.FixedProfileJet.ExhaustionData
