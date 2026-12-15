module

public import EllipticPdes.Poincare.GraphBounded
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! The existing slab estimate gives an explicit radius-squared Poincare bound on a ball. -/

@[expose] public section

namespace JSPPenrose

noncomputable section

open MeasureTheory Metric Set EllipticPdes
open scoped Topology RealInnerProductSpace

theorem h01_ball_poincare
    (center : EuclideanSpace ℝ (Fin 3)) (radius : ℝ)
    (function : H1Graph.H01 volume (ball center radius)) :
    ‖H1Graph.fnL function.val‖ ^ (2 : ℕ) ≤
      2 * radius ^ (2 : ℕ) * ‖H1Graph.gradL function.val‖ ^ (2 : ℕ) := by
  let vector : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hnorm : ‖vector‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0
  let functional := innerSL ℝ vector
  have hunit : functional vector = 1 := by simp only [functional, innerSL_apply_apply, real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hsubset : ball center radius ⊆ functional ⁻¹' Ioo (functional center - radius) (functional center + radius) := by
    intro point hpoint
    have hpair := abs_real_inner_le_norm vector (point - center)
    rw [hnorm, one_mul] at hpair
    have hsmall : ‖point - center‖ < radius := by simpa only [mem_ball, dist_eq_norm] using hpoint
    have hvalue : functional point - functional center = inner ℝ vector (point - center) := by
      simp only [functional, innerSL_apply_apply, inner_sub_right]
    change functional center - radius < functional point ∧ functional point < functional center + radius
    rw [← hvalue] at hpair
    constructor <;> linarith [(abs_le.mp hpair).1, (abs_le.mp hpair).2]
  have hclosed : IsClosed {graph : H1Graph volume (ball center radius) |
      ‖H1Graph.fnL graph‖ ^ (2 : ℕ) ≤
        2 * radius ^ (2 : ℕ) * ‖H1Graph.gradL graph‖ ^ (2 : ℕ)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  apply H1Graph.H01_subset_of_isClosed hclosed (fun test => ?_) function.property
  have h := H1Graph.poincare_testGraphₗ_of_subset_slab (μ := volume) functional hunit hnorm hsubset test
  change ‖H1Graph.fnL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ) ≤
    2 * radius ^ (2 : ℕ) *
      ‖H1Graph.gradL (H1Graph.testGraphₗ volume (ball center radius) test)‖ ^ (2 : ℕ)
  convert h using 1 <;> ring

end

end JSPPenrose
