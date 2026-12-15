/-
Copyright (c) 2026 Alejandro Soto Franco. All rights reserved.
Released under Apache 2.0 license as described in third_party/elliptic-pde/LICENSE.

The annular barrier argument adapts the proof of the Hopf lemma in
EllipticPDE commit c47acceaf985f59e1cf3257ffea077a73ea99dae. This version
uses a derivative within the closed domain at the boundary point.
-/

module

public import JSPPenrose.EllipticStrongMaximum

/-!
One-sided boundary derivatives suffice in the Hopf lemma. The derivative
is taken within the closed domain and evaluated on the outward radius
of an interior tangent ball.
-/

@[expose] public section

namespace JSPPenrose.Elliptic

noncomputable section

open Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem annulus_radial_tangent {center point : E} {radius : ℝ}
    (hradius : 0 < radius) (hpoint : dist point center = radius) :
    (1 / 4 : ℝ) • (center - point) ∈
      posTangentConeAt (insert point (ball center radius \ closedBall center (radius / 2))) point := by
  refine mem_posTangentConeAt_of_segment_subset ?_
  rw [segment_eq_image']
  rintro _ ⟨parameter, hparameter, rfl⟩
  rcases eq_or_lt_of_le hparameter.1 with hzero | hpositive
  · simp [← hzero]
  · simp only [add_sub_cancel_left, smul_smul]
    refine Or.inr ⟨?_, ?_⟩
    · rw [mem_ball, dist_add_smul_sub_center hpoint (by nlinarith [hparameter.2])]
      nlinarith [hparameter.2]
    · rw [mem_closedBall, not_le, dist_add_smul_sub_center hpoint (by nlinarith [hparameter.2])]
      nlinarith [hparameter.2]

theorem derivative_pos_of_add_barrier_le {function : E → ℝ} {center point : E}
    {radius parameter scalar : ℝ} (hradius : 0 < radius) (hparameter : 0 < parameter)
    (hscalar : 0 < scalar) (hpoint : dist point center = radius)
    {derivative : E →L[ℝ] ℝ}
    (hdifferentiable : HasFDerivWithinAt function derivative (closedBall center radius) point)
    (hbound : ∀ other ∈ ball center radius \ closedBall center (radius / 2),
      function other + scalar * barrier parameter radius center other ≤ function point) :
    0 < derivative (point - center) := by
  have hderivative : HasFDerivWithinAt
      (fun other => function other + scalar * barrier parameter radius center other)
      (derivative + scalar • fderiv ℝ (barrier parameter radius center) point)
      (closedBall center radius) point :=
    hdifferentiable.add (((contDiff_barrier parameter radius center (n := 2)).differentiable
      (by simp) point).hasFDerivAt.const_mul scalar).hasFDerivWithinAt
  have hmaximum : IsLocalMaxOn
      (fun other => function other + scalar * barrier parameter radius center other)
      (insert point (ball center radius \ closedBall center (radius / 2))) point := by
    refine (isMaxOn_iff.2 fun other hother => ?_).isLocalMaxOn
    rcases hother with rfl | hother
    · exact le_rfl
    · rw [barrier_eq_zero parameter hpoint, mul_zero, add_zero]
      exact hbound other hother
  have hsubset : insert point (ball center radius \ closedBall center (radius / 2)) ⊆
      closedBall center radius := by
    intro other hother
    rcases hother with rfl | hother
    · exact mem_closedBall.mpr hpoint.le
    · exact ball_subset_closedBall hother.1
  have hnormal := hmaximum.hasFDerivWithinAt_nonpos (hderivative.mono hsubset)
    (annulus_radial_tangent hradius hpoint)
  have hreverse : derivative (center - point) = -derivative (point - center) := by
    rw [← neg_sub, map_neg]
  simp only [add_apply, smul_apply, map_smul, smul_eq_mul,
    fderiv_barrier_radial parameter radius hpoint, hreverse] at hnormal
  have hpositive : 0 < scalar * (2 * parameter * radius ^ 2 * barrierExp parameter center point) := by
    have := barrierExp_pos parameter center point
    positivity
  linarith

namespace nondivOperator

variable [FiniteDimensional ℝ E]
variable {coefficient : E → E →L[ℝ] E} {drift : E → E} {zeroth : E → ℝ}
  {ellipticity traceBound driftBound zerothBound : ℝ}

theorem hopf_lemma_ball_within {center point : E} {radius : ℝ} (hradius : 0 < radius)
    (helliptic : IsUniformlyElliptic coefficient (ball center radius) ellipticity)
    (htrace : ∀ other ∈ ball center radius,
      LinearMap.trace ℝ E (coefficient other : E →ₗ[ℝ] E) ≤ traceBound)
    (hdrift : ∀ other ∈ ball center radius, ‖drift other‖ ≤ driftBound)
    (hzeroth : ∀ other ∈ ball center radius, 0 ≤ zeroth other)
    (hzerothBound : ∀ other ∈ ball center radius, zeroth other ≤ zerothBound)
    {function : E → ℝ} (hsmooth : ContDiffOn ℝ 2 function (ball center radius))
    (hcontinuous : ContinuousOn function (closedBall center radius))
    (hoperator : ∀ other ∈ ball center radius, nondivOperator coefficient drift zeroth function other ≤ 0)
    (hpoint : dist point center = radius)
    (hstrict : ∀ other ∈ ball center radius, function other < function point)
    (hvalue : ∀ other ∈ ball center radius, 0 ≤ zeroth other * function point)
    {derivative : E →L[ℝ] ℝ}
    (hdifferentiable : HasFDerivWithinAt function derivative (closedBall center radius) point) :
    0 < derivative (point - center) := by
  obtain ⟨parameter, scalar, hparameter, hscalar, hbarrier⟩ :=
    exists_add_barrier_le hradius helliptic htrace hdrift hzeroth hzerothBound hsmooth
      hcontinuous hoperator hpoint hstrict hvalue
  exact derivative_pos_of_add_barrier_le hradius hparameter hscalar hpoint hdifferentiable hbarrier

theorem hopf_lemma_within {region : Set E}
    (helliptic : IsUniformlyElliptic coefficient region ellipticity)
    (htrace : ∀ other ∈ region, LinearMap.trace ℝ E (coefficient other : E →ₗ[ℝ] E) ≤ traceBound)
    (hdrift : ∀ other ∈ region, ‖drift other‖ ≤ driftBound)
    (hzeroth : ∀ other ∈ region, 0 ≤ zeroth other)
    (hzerothBound : ∀ other ∈ region, zeroth other ≤ zerothBound)
    {function : E → ℝ} (hsmooth : ContDiffOn ℝ 2 function region)
    (hcontinuous : ContinuousOn function (closure region))
    (hoperator : ∀ other ∈ region, nondivOperator coefficient drift zeroth function other ≤ 0)
    {center point : E} {radius : ℝ} (hradius : 0 < radius) (hball : ball center radius ⊆ region)
    (hpoint : dist point center = radius)
    (hstrict : ∀ other ∈ region, function other < function point)
    (hvalue : ∀ other ∈ region, 0 ≤ zeroth other * function point)
    {derivative : E →L[ℝ] ℝ}
    (hdifferentiable : HasFDerivWithinAt function derivative (closure region) point) :
    0 < derivative (point - center) := by
  have hclosed : closedBall center radius ⊆ closure region := by
    rw [← closure_ball center hradius.ne']
    exact closure_mono hball
  exact hopf_lemma_ball_within hradius (helliptic.mono hball)
    (fun other hother => htrace other (hball hother))
    (fun other hother => hdrift other (hball hother))
    (fun other hother => hzeroth other (hball hother))
    (fun other hother => hzerothBound other (hball hother))
    (hsmooth.mono hball) (hcontinuous.mono hclosed)
    (fun other hother => hoperator other (hball hother)) hpoint
    (fun other hother => hstrict other (hball hother))
    (fun other hother => hvalue other (hball hother)) (hdifferentiable.mono hclosed)

theorem exists_interior_maximum_of_boundary_derivative {region : Set E}
    (helliptic : IsUniformlyElliptic coefficient region ellipticity)
    (htrace : ∀ other ∈ region, LinearMap.trace ℝ E (coefficient other : E →ₗ[ℝ] E) ≤ traceBound)
    (hdrift : ∀ other ∈ region, ‖drift other‖ ≤ driftBound)
    (hzeroth : ∀ other ∈ region, 0 ≤ zeroth other)
    (hzerothBound : ∀ other ∈ region, zeroth other ≤ zerothBound)
    {function : E → ℝ} (hsmooth : ContDiffOn ℝ 2 function region)
    (hcontinuous : ContinuousOn function (closure region))
    (hoperator : ∀ other ∈ region, nondivOperator coefficient drift zeroth function other ≤ 0)
    {center point : E} {radius : ℝ} (hradius : 0 < radius) (hball : ball center radius ⊆ region)
    (hpoint : dist point center = radius)
    (hmaximum : ∀ other ∈ region, function other ≤ function point)
    (hvalue : ∀ other ∈ region, 0 ≤ zeroth other * function point)
    {derivative : E →L[ℝ] ℝ}
    (hdifferentiable : HasFDerivWithinAt function derivative (closure region) point)
    (hnormal : derivative (point - center) ≤ 0) :
    ∃ other ∈ region, function other = function point := by
  by_contra hnone
  have hstrict : ∀ other ∈ region, function other < function point := by
    intro other hother
    exact lt_of_le_of_ne (hmaximum other hother) (fun hequal => hnone ⟨other, hother, hequal⟩)
  have hhopf := hopf_lemma_within helliptic htrace hdrift hzeroth hzerothBound hsmooth
    hcontinuous hoperator hradius hball hpoint hstrict hvalue hdifferentiable
  exact (not_lt_of_ge hnormal) hhopf

end nondivOperator

end

end JSPPenrose.Elliptic
