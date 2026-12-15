module
public import JSPPenrose.ManifoldOuterGradient
public import TwoEndedOuterUnique

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedAxisFreezing
open MeasureTheory Set Metric Manifold SmoothCoordinateChart OuterAtlas
open scoped Manifold Topology ContDiff
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]

/-- The actual sphere of a truncated one-ended exterior. -/
theorem actual_outer_sphere_gradient_neighborhood
    (data : SmoothInitialData M) (endChart : AsymptoticEnd M) (radius : ℝ)
    (hlarge : endChart.radius<radius) (hcore : endChart.compactSet⊆interior (endChart.outerTail radius)ᶜ)
    (center : SpatialPoint) (hc : ‖center‖=radius)
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M→ℝ) (penalty : ℝ→ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀)
    (h₁ : Continuous P₁) (hp : Continuous penalty) :
    OuterGradientNeighborhood (endChart.outerTail radius)ᶜ data scale floor ceiling cap δ τ ε size hs
      ρ P₀ P₁ penalty (endChart.chart.symm center) := by
  obtain ⟨c,hS,h0,_,_,_,hsrc,hside,hmetric⟩ := exists_normalized_outer_sphere_patch data endChart radius hlarge center hc
  exact intrinsic_outer_gradient_on_normalized_chart _ data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp
    (endChart.outerTail_isOpen hlarge.le).isClosed_compl (endChart.uniqueMDiffOn_compl_outerTail hlarge hcore)
    _ c hS h0 hsrc (fun y hy => ⟨(hside y hy).1,(hside y hy).2.1⟩) hmetric

theorem isOpen_chartOuterTail (c : SmoothCoordinateChart M) (R : ℝ) : IsOpen (chartOuterTail c R) :=
  c.chart.continuousOn.isOpen_inter_preimage c.chart.open_source (isOpen_lt continuous_const continuous_norm)

theorem isClosed_twoEndTruncation (c b : SmoothCoordinateChart M) (R T : ℝ) : IsClosed (twoEndTruncation c b R T) :=
  ((isOpen_chartOuterTail c R).union (isOpen_chartOuterTail b T)).isClosed_compl

/-- The same estimate on either true truncation sphere of a two-ended carrier. -/
theorem two_end_outer_sphere_gradient_neighborhood
    (data : SmoothInitialData M) (c b : SmoothCoordinateChart M) (ends : Disjoint c.chart.source b.chart.source)
    (R T : ℝ) (hR : 0<R) (hT : 0<T) (center : SpatialPoint) (hc : ‖center‖=R) (ht : center∈c.chart.target)
    (hsrc : c.chart.source ⊆ (𝓡∂ 3).interior M)
    (hcore : (c.chart.source ∪ b.chart.source)ᶜ ⊆ interior (twoEndTruncation c b R T))
    (scale floor ceiling cap δ τ ε size : ℝ) (hs : 0<scale)
    (ρ P₀ P₁ : M→ℝ) (penalty : ℝ→ℝ) (hρ : Continuous ρ) (h₀ : Continuous P₀)
    (h₁ : Continuous P₁) (hp : Continuous penalty) :
    OuterGradientNeighborhood (twoEndTruncation c b R T) data scale floor ceiling cap δ τ ε size hs
      ρ P₀ P₁ penalty (c.chart.symm center) := by
  obtain ⟨chart,hS,h0,_,_,hcs,hside,hmetric⟩ := exists_two_ended_outer_sphere_patch data c b ends R T hR center hc ht
  exact intrinsic_outer_gradient_on_normalized_chart _ data scale floor ceiling cap δ τ ε size hs ρ P₀ P₁ penalty hρ h₀ h₁ hp
    (isClosed_twoEndTruncation c b R T) (uniqueMDiffOn_twoEndTruncation c b ends R T hR hT hcore)
    _ chart hS h0 (hcs.trans hsrc) (fun y hy => ⟨(hside y hy).1,(hside y hy).2.1⟩) hmetric

end JSPPenrose.FixedAxisFreezing
