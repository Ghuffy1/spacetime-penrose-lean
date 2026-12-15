module

public import JSPPenrose.MorreyDirichletTruncation
public import JSPPenrose.H01BallPoincare

/-! A source-measure level bound implies the corresponding original-volume bound. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace

theorem dirichlet_upper_bound_of_source_level_zero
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
        (H1Graph.gradL test.val point)) = ∫ point, H1Graph.fnL test.val point ∂measure)
    (level : ℝ) (hlevel : 0 ≤ level)
    (hsourceLevel : measure {point | level < H1Graph.fnL function.val point} = 0) :
    ∀ᵐ point ∂volume.restrict (ball center radius), H1Graph.fnL function.val point ≤ level := by
  obtain ⟨truncation, hvalueVolume, hvalue, hgradient, henergy⟩ :=
    dirichlet_upper_truncation_energy isOpen_ball coefficient hmeasurable coefficientBound
      hcoefficientBound ellipticity hcoercive measure habsolutelyContinuous function hequation level hlevel
  have hsourceUpper : ∀ᵐ point ∂measure, H1Graph.fnL function.val point ≤ level := by
    exact ae_iff.mpr (by simpa only [not_le] using hsourceLevel)
  have hsourceZero : H1Graph.fnL truncation.val =ᵐ[measure] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    filter_upwards [hvalue, hsourceUpper] with point hpoint hupper
    simpa only [hpoint, Pi.zero_apply, max_eq_right (sub_nonpos.mpr hupper)]
  have hintegral : (∫ point, H1Graph.fnL truncation.val point ∂measure) = 0 := by
    simpa only [Pi.zero_apply, integral_zero] using integral_congr_ae hsourceZero
  rw [hintegral] at henergy
  have hgradientNorm : ‖H1Graph.gradL truncation.val‖ = 0 := by
    exact (sq_nonpos_iff _).mp (nonpos_of_mul_nonpos_right henergy hellipticity)
  have hpoincare := h01_ball_poincare center radius truncation
  rw [hgradientNorm, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] at hpoincare
  have hvalueNorm : ‖H1Graph.fnL truncation.val‖ = 0 := by
    exact (sq_nonpos_iff _).mp hpoincare
  have hvalueLp : H1Graph.fnL truncation.val = 0 := norm_eq_zero.mp hvalueNorm
  have hvalueZero : H1Graph.fnL truncation.val =ᵐ[volume.restrict (ball center radius)] (0 : EuclideanSpace ℝ (Fin 3) → ℝ) := by
    rw [hvalueLp]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (ball center radius))
  filter_upwards [hvalueVolume, hvalueZero] with point hpoint hzero
  have htruncationZero : max (H1Graph.fnL function.val point - level) 0 = 0 :=
    hpoint.symm.trans hzero
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq htruncationZero)

end

end JSPPenrose
