module

public import JSPPenrose.ArtificialSphereCoordinates
public import JSPPenrose.LocalNormalizedScalarEquation

/-! The coordinate radial defect has a strictly inward derivative at the artificial sphere. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ArtificialSphereCoordinates

noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem radialDefect_hasFDerivAt (radius : ℝ) (coordinate : SpatialPoint) :
    HasFDerivAt (radialDefect radius)
      ((2 * radius)⁻¹ • (-((2 : ℝ) • innerSL ℝ coordinate))) coordinate := by
  change HasFDerivAt (fun point : SpatialPoint =>
    (2 * radius)⁻¹ * (radius ^ 2 - ‖point‖ ^ 2)) _ coordinate
  simpa only [Pi.sub_apply, zero_sub, two_smul] using
    ((hasFDerivAt_const (radius ^ 2) coordinate).sub
      (hasStrictFDerivAt_norm_sq coordinate).hasFDerivAt).const_mul ((2 * radius)⁻¹)

theorem radialDefect_derivative_radial (radius : ℝ) (hradius : 0 < radius)
    (coordinate : SpatialPoint) (hcoordinate : ‖coordinate‖ = radius) :
    fderiv ℝ (radialDefect radius) coordinate (-coordinate) = radius := by
  rw [(radialDefect_hasFDerivAt radius coordinate).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    innerSL_apply_apply, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, smul_eq_mul,
    hcoordinate]
  field_simp [hradius.ne']
  <;> ring

theorem radialDefect_endChart_derivative (endChart : AsymptoticEnd M)
    {radius : ℝ} (hlarge : endChart.radius < radius) {point : M}
    (hpoint : point ∈ endChart.chart.source) (hsphere : ‖endChart.chart point‖ = radius) :
    ∃ vector : SpatialTangent point,
      mvfderiv (I := 𝓡∂ 3) (radialDefect radius ∘ endChart.chart) point vector = radius := by
  have hradius : 0 < radius := endChart.radius_pos.trans hlarge
  have hsurjective := endChart.chart_differentiable.mfderiv_surjective hpoint
  obtain ⟨vector, hvector⟩ := hsurjective (-endChart.chart point)
  refine ⟨vector, ?_⟩
  have hchain := mvfderiv_comp_apply point
    (radialDefect_hasFDerivAt radius (endChart.chart point)).differentiableAt.mdifferentiableAt
    (endChart.chart_differentiable.mdifferentiableAt hpoint) vector
  rw [mvfderiv_eq_fderiv, hvector] at hchain
  exact hchain.trans (radialDefect_derivative_radial radius hradius _ hsphere)

end

end JSPPenrose.ArtificialSphereCoordinates
