module
public import JSPPenrose.C1ManifoldOuterGradient
public import JSPPenrose.ActualSphereGradient
public import TwoEndedOuterUnique

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Set Metric Manifold SmoothCoordinateChart OuterAtlas
open scoped Manifold Topology ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- The same estimate on either true truncation sphere of a two-ended carrier. -/
theorem two_end_outer_sphere_c1_tensor_gradient_neighborhood
    (data : SmoothInitialData M) (c b : SmoothCoordinateChart M) (ends : Disjoint c.chart.source b.chart.source)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (center : SpatialPoint) (hc : ‖center‖=R) (ht : center∈c.chart.target)
    (hsrc : c.chart.source ⊆ (𝓡∂ 3).interior M)
    (hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b R T))
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M→ℝ) (penalty : ℝ→ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀)
    (h₁ : Continuous P₁) (hp : Continuous penalty) :
    C1TensorOuterGradientNeighborhood (twoEndTruncation c b R T) data scale floor ceiling cap δ τ ε size hs
      ρ P₀ P₁ penalty (c.chart.symm center) := by
  obtain ⟨chart,hS,h0,_,_,hcs,hside,hmix,hmetric⟩ := exists_two_ended_outer_sphere_patch_with_orthogonality data c b ends R T hR center hc ht
  exact intrinsic_c1_tensor_outer_gradient_on_normalized_chart _ data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp
    (isClosed_twoEndTruncation c b R T) (uniqueMDiffOn_twoEndTruncation c b ends R T hR hT hcore)
    _ chart hS h0 (hcs.trans hsrc) (fun y hy => ⟨(hside y hy).1,(hside y hy).2.1⟩) hmix hmetric

end JSPPenrose.FixedAxisFreezing
