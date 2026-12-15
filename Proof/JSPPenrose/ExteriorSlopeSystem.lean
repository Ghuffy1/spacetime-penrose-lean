import JSPPenrose.ExteriorSlopePair
import JSPPenrose.ExteriorJetControl

/-! A joint estimate for the gradient and Hessian under a bound on the natural scale of the system. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {A : TensorField} {p : SpatialPoint} {R b F : ℝ} {u : SpatialPoint → ℝ}

theorem jet_size_nonneg (f z : SpatialPoint → ℝ) (x : SpatialPoint) :
    0 ≤ jetSize f z x := add_nonneg (norm_nonneg _) (norm_nonneg _)

theorem jet_size_continuous {f z : SpatialPoint → ℝ} {x : SpatialPoint}
    (hf : ContDiffAt ℝ 3 f x) (hz : ContDiffAt ℝ 2 z x) :
    ContinuousAt (jetSize f z) x := by
  obtain ⟨h₁,h₂⟩ := grad_hess_continuous hf hz
  exact h₁.norm.add h₂.norm

theorem joint_slope {B : SpatialPoint → ℝ} {K M a : ℝ} {f z : SpatialPoint → ℝ}
    (hR : 0 < R) (hK : 0 ≤ K) (hM : 0 < M) (ha : 0 ≤ a)
    (hb : ∀ y ∈ closedBall p R, JetBound A f z y K (B y))
    (hv : ∀ y ∈ closedBall p R, |z y| ≤ M ∧ ‖grad f y‖ ≤ M)
    (hg : ∀ y ∈ closedBall p R, 0 ≤ B y ∧ B y + jetSize f z y ≤ a)
    (hs : 3000*R*(K*a) ≤ 1) :
    R * jetSize f z p ≤ 4020 * (M + K*(R*a)^2) := by
  have h : SlopeBall A p R := by
    refine slope_of_derivative hR (mul_nonneg hK ha) hs (fun y hy => (hb y hy).close)
      (fun y hy => (hb y hy).regular) (fun y hy i => ?_)
    exact ((hb y hy).change_A i).trans (mul_le_mul_of_nonneg_left (hg y hy).2 hK)
  have h₁ : 0 < M/R^2 := by positivity
  have h₂ : 0 ≤ K*a^2 := by positivity
  have h₃ : M/R^2*R^2 = M := div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')
  have h₄ (y) (hy : y ∈ closedBall p R) : K*(B y + jetSize f z y)^2 ≤ K*a^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg (hg y hy).1 (jet_size_nonneg _ _ _)) (hg y hy).2 _) hK
  have hz : SlopeTest A p R (M/R^2) (K*a^2) z :=
    ⟨h₁,h₂,fun y hy => (hb y hy).z_C2,fun y hy => (hv y hy).1.trans_eq h₃.symm,
      fun y hy => (hb y hy).z_eq.trans (h₄ y hy)⟩
  have hf (j) : SlopeTest A p R (M/R^2) (K*a^2) (partialD j f) := by
    refine ⟨h₁,h₂,fun y hy => first_component_regular (hb y hy).f_C3 j,fun y hy => ?_,
      fun y hy => ((hb y hy).f_eq j).trans (h₄ y hy)⟩
    exact (norm_le_pi_norm (grad f y) j).trans ((hv y hy).2.trans_eq h₃.symm)
  refine (mul_le_mul_of_nonneg_left (h.gradient_pair hz hf) hR.le).trans_eq ?_
  field_simp

end JSPPenrose.FixedProfileJet.Exterior
