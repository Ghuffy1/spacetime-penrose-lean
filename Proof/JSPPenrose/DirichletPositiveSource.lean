module

public import JSPPenrose.MorreyDirichletTruncation
public import JSPPenrose.H01BallPoincare

/-! A positive measure source gives a nonnegative actual H01 Dirichlet solution. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace

theorem dirichlet_nonnegative_of_positive_source
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (coefficient : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (hmeasurable : AEStronglyMeasurable coefficient (volume.restrict (ball center radius)))
    (coefficientBound : ℝ)
    (hcoefficientBound : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖coefficient point‖ ≤ coefficientBound)
    (ellipticity : ℝ) (hellipticity : 0 < ellipticity)
    (hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius),
      ∀ vector : EuclideanSpace ℝ (Fin 3), ellipticity * ‖vector‖ ^ (2 : ℕ) ≤
        inner ℝ (coefficient point vector) vector)
    (measure : Measure (EuclideanSpace ℝ (Fin 3)))
    (habsolutelyContinuous : measure ≪ volume.restrict (ball center radius))
    (function : H1Graph.H01 volume (ball center radius))
    (hequation : ∀ test : H1Graph.H01 volume (ball center radius),
      (∫ point in ball center radius, inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure) :
    ∀ᵐ point ∂volume.restrict (ball center radius), 0 ≤ H1Graph.fnL function.val point := by
  obtain ⟨negativePart, hnegativePart, hvalue, hgradient⟩ :=
    H1Graph.exists_mem_H01_posPart_sub_const isOpen_ball
      ((H1Graph.H01 volume (ball center radius)).neg_mem function.property) (le_refl (0 : ℝ))
  let test : H1Graph.H01 volume (ball center radius) := ⟨negativePart, hnegativePart⟩
  have hnegValue : H1Graph.fnL (-function.val) =ᵐ[volume.restrict (ball center radius)]
      (fun point => -H1Graph.fnL function.val point) := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hnegGradient : H1Graph.gradL (-function.val) =ᵐ[volume.restrict (ball center radius)]
      (fun point => -H1Graph.gradL function.val point) := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hsourceNonnegative : ∀ᵐ point ∂measure, 0 ≤ H1Graph.fnL test.val point := by
    filter_upwards [habsolutelyContinuous.ae_le hvalue] with point hpoint
    rw [hpoint]
    exact le_max_right _ _
  have hflux (graph : H1Graph volume (ball center radius)) :
      Integrable (fun point => inner ℝ (coefficient point (H1Graph.gradL graph point))
        (H1Graph.gradL test.val point)) (volume.restrict (ball center radius)) := by
    let action := BoundedL2Multiplier.field coefficient hmeasurable coefficientBound hcoefficientBound
      (H1Graph.gradL graph)
    apply (L2.integrable_inner (𝕜 := ℝ) action (H1Graph.gradL test.val)).congr
    filter_upwards [BoundedL2Multiplier.field_ae coefficient hmeasurable coefficientBound
      hcoefficientBound (H1Graph.gradL graph)] with point hpoint
    rw [hpoint]
  have henergyIdentity :
      (∫ point in ball center radius, inner ℝ (coefficient point (H1Graph.gradL function.val point))
        (H1Graph.gradL test.val point)) =
      -(∫ point in ball center radius, inner ℝ (coefficient point (H1Graph.gradL test.val point))
        (H1Graph.gradL test.val point)) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [hgradient, hnegGradient] with point hgradientPoint hnegPoint
    change inner ℝ (coefficient point (H1Graph.gradL function.val point)) (H1Graph.gradL negativePart point) =
      -(inner ℝ (coefficient point (H1Graph.gradL negativePart point)) (H1Graph.gradL negativePart point))
    rw [hgradientPoint]
    split_ifs with hactive
    · rw [map_neg] at hnegPoint
      simp only [hnegPoint, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    · simp only [inner_zero_right, map_zero, inner_zero_left, neg_zero]
  have henergyNonpositive :
      (∫ point in ball center radius, inner ℝ (coefficient point (H1Graph.gradL test.val point))
        (H1Graph.gradL test.val point)) ≤ 0 := by
    have hsource := integral_nonneg_of_ae hsourceNonnegative
    rw [← hequation test, henergyIdentity] at hsource
    exact neg_nonneg.mp hsource
  have hgradientSquare : Integrable (fun point => ‖H1Graph.gradL test.val point‖ ^ (2 : ℕ))
      (volume.restrict (ball center radius)) := by
    simpa only [real_inner_self_eq_norm_sq] using
      L2.integrable_inner (𝕜 := ℝ) (H1Graph.gradL test.val) (H1Graph.gradL test.val)
  have henergyLower : ellipticity * ‖H1Graph.gradL test.val‖ ^ (2 : ℕ) ≤ 0 := by
    have hnorm : ‖H1Graph.gradL test.val‖ ^ (2 : ℕ) =
        ∫ point in ball center radius, ‖H1Graph.gradL test.val point‖ ^ (2 : ℕ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      simp only [real_inner_self_eq_norm_sq]
    rw [hnorm, ← integral_const_mul]
    apply (integral_mono_ae (hgradientSquare.const_mul ellipticity) (hflux test.val) ?_).trans
      henergyNonpositive
    filter_upwards [hcoercive] with point hpoint
    exact hpoint (H1Graph.gradL test.val point)
  have hgradientNorm : ‖H1Graph.gradL test.val‖ = 0 :=
    (sq_nonpos_iff _).mp (nonpos_of_mul_nonpos_right henergyLower hellipticity)
  have hpoincare := h01_ball_poincare center radius test
  rw [hgradientNorm, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at hpoincare
  have hvalueLp : H1Graph.fnL test.val = 0 := norm_eq_zero.mp ((sq_nonpos_iff _).mp hpoincare)
  have hvalueZero : H1Graph.fnL test.val =ᵐ[volume.restrict (ball center radius)] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    rw [hvalueLp]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (ball center radius))
  filter_upwards [hvalue, hnegValue, hvalueZero] with point hpoint hnegPoint hzero
  rw [hnegPoint, sub_zero] at hpoint
  have hnegative : -H1Graph.fnL function.val point ≤ 0 :=
    (le_max_left _ _).trans_eq (hpoint.symm.trans hzero)
  exact neg_nonpos.mp hnegative

end

end JSPPenrose
