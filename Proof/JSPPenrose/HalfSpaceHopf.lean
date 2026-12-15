module

public import JSPPenrose.HalfSpaceTangentBall
public import JSPPenrose.OneSidedHopf

/-!
A homogeneous Neumann maximum in a half-space neighborhood is also
attained in its interior for a uniformly elliptic scalar subsolution.
The boundary derivative is taken within the half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryModel

noncomputable section

open Filter Manifold Metric Set
open scoped Topology

theorem exists_interior_maximum_of_neumann
    {region : Set SpatialPoint} {point : SpatialPoint}
    (hpoint : point 0 = 0) (hregion : region ∈ 𝓝[range (𝓡∂ 3)] point)
    {coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint}
    {drift : SpatialPoint → SpatialPoint} {ellipticity traceBound driftBound : ℝ}
    (helliptic : Elliptic.IsUniformlyElliptic coefficient
      (region ∩ interior (range (𝓡∂ 3))) ellipticity)
    (htrace : ∀ other ∈ region ∩ interior (range (𝓡∂ 3)),
      LinearMap.trace ℝ SpatialPoint (coefficient other : SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ traceBound)
    (hdrift : ∀ other ∈ region ∩ interior (range (𝓡∂ 3)), ‖drift other‖ ≤ driftBound)
    {function : SpatialPoint → ℝ}
    (hsmooth : ContDiffOn ℝ 2 function (region ∩ interior (range (𝓡∂ 3))))
    (hcontinuous : ContinuousOn function region)
    (hoperator : ∀ other ∈ region ∩ interior (range (𝓡∂ 3)),
      Elliptic.nondivOperator coefficient drift (fun _ => 0) function other ≤ 0)
    (hmaximum : ∀ other ∈ region, function other ≤ function point)
    {derivative : SpatialPoint →L[ℝ] ℝ}
    (hdifferentiable : HasFDerivWithinAt function derivative (range (𝓡∂ 3)) point)
    {normal : SpatialPoint} (hinward : 0 < normal 0) (hneumann : derivative normal = 0) :
    ∃ other ∈ region ∩ interior (range (𝓡∂ 3)), function other = function point := by
  have hhalfspace : point ∈ range (𝓡∂ 3) := by
    have hrange : range (𝓡∂ 3) = {coordinate : SpatialPoint | 0 ≤ coordinate 0} :=
      range_euclideanHalfSpace 3
    rw [hrange]
    exact hpoint.ge
  have hlocal : IsLocalMaxOn function (range (𝓡∂ 3)) point := by
    filter_upwards [hregion] with other hother
    exact hmaximum other hother
  have hzero := derivative_eq_zero_of_neumann_maximum
    hhalfspace hdifferentiable hlocal hinward hneumann
  obtain ⟨radius, hradius, hclosed, hinterior, htouch⟩ := exists_tangent_ball hpoint hregion
  have hball : ball (tangentBallCenter point radius) radius ⊆
      region ∩ interior (range (𝓡∂ 3)) :=
    fun other hother => ⟨hclosed (ball_subset_closedBall hother), hinterior hother⟩
  by_contra hnone
  have hstrict : ∀ other ∈ ball (tangentBallCenter point radius) radius,
      function other < function point := by
    intro other hother
    exact lt_of_le_of_ne (hmaximum other (hball hother).1)
      (fun hequal => hnone ⟨other, hball hother, hequal⟩)
  have hhopf := Elliptic.nondivOperator.hopf_lemma_ball_within hradius
    (helliptic.mono hball) (fun other hother => htrace other (hball hother))
    (fun other hother => hdrift other (hball hother))
    (fun _ _ => le_rfl) (zerothBound := 0) (fun _ _ => le_rfl)
    (hsmooth.mono hball) (hcontinuous.mono hclosed)
    (fun other hother => hoperator other (hball hother)) htouch hstrict
    (fun _ _ => by simp)
    (hdifferentiable.mono (tangent_closedBall_subset_halfSpace hpoint radius))
  rw [hzero, zero_apply] at hhopf
  exact (lt_irrefl (0 : ℝ)) hhopf

end

end JSPPenrose.BoundaryModel
