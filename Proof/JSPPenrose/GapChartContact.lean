import JSPPenrose.GapWeight

/-! Pulling a smooth exterior test back to the compact set at first contact. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


def onChart (c : SmoothCoordinateChart M) (D : Set M) :=
  c.chart.target ∩ c.chart.symm ⁻¹' D

theorem onChart_open (c : SmoothCoordinateChart M) (ho : IsOpen D) : IsOpen (onChart c D) :=
  c.chart.continuousOn_symm.isOpen_inter_preimage c.chart.open_target ho

theorem closure_onChart (he : IsClosed E) (hy : y ∈ c.chart.target)
    (hy' : y ∈ closure (onChart c (interior E))) : c.chart.symm y ∈ E := by
  apply closure_minimal _ he (mem_closure_image (c.chart.continuousAt_symm hy) hy')
  rintro _ ⟨z,hz,rfl⟩
  exact interior_subset hz.2

def core (c : SmoothCoordinateChart M) (a : SpatialPoint) (R : ℝ) (D : Set M) :=
  closedBall a R ∩ c.chart.symm ⁻¹' D

theorem core_compact (hc : closedBall a R ⊆ c.chart.target) (hd : IsClosed D) :
    IsCompact (core c a R D) :=
  (isCompact_closedBall _ _).of_isClosed_subset
    ((c.chart.continuousOn_symm.mono hc).preimage_isClosed_of_isClosed isClosed_closedBall hd)
    inter_subset_left

theorem pull_contact (hc : closedBall a R ⊆ c.chart.target)
    (hd : ExpansionBound data s l D) (he : IsClosed E)
    (hx : x ∈ core c a R D) (hx' : x ∈ ball a R)
    (hv : Within (core c a R D) (weight a R) t (closure (onChart c (interior E))))
    (hp : y ∈ c.chart.target) {φ : SpatialPoint → ℝ}
    (hz : φ y = 0) (hs : ∀ᶠ z in 𝓝 y, c.chart.symm z ∈ E → φ z ≤ 0)
    {F : SpatialPoint → SpatialPoint} (hf : F x = y) (hfc : ContinuousAt F x)
    (hw : ∀ᶠ z in 𝓝 x, F z ∈ closedBall z (t * weight a R z))
    (hφ : ContDiffAt ℝ 2 (φ ∘ F) x) (hgrad : grad (φ ∘ F) x ≠ 0) :
    chartExpansion data c s (φ ∘ F) x ≤ l := by
  apply hd c x (hc hx.1) hx.2 _ hφ hgrad (by rw [Function.comp_apply,hf,hz])
  have ht : Tendsto F (𝓝 x) (𝓝 y) := hf ▸ hfc.tendsto
  filter_upwards [isOpen_ball.mem_nhds hx',ht.eventually hs,hw,
    ht.eventually (c.chart.open_target.eventually_mem hp)] with z hz' h h' hz'' hD
  exact h (closure_onChart he hz'' (hv z ⟨ball_subset_closedBall hz',hD⟩ h'))

end SupportGap

end JSPPenrose.FixedProfileJet.ExhaustionData
