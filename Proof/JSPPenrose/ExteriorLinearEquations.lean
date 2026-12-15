import JSPPenrose.ExteriorStateDerivative

/-! Eliminating the divergence and differentiating the first equation in the common principal operator. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} {U : Fields} {x : SpatialPoint}

theorem Parameters.Solves.linear_second (h : D.Solves U x)
    (hb : ContDiffAt ℝ 1 (D.B U) x) :
    factor D.n D.hn (U.state x) * L (D.A U) U.z x =
      D.secondRhs U x - ∑ i, ∑ j, tensorPartialDerivative i (D.B U) x i j * grad U.z x j := by
  have eq := h.divergence
  rw [coordinateFlux_divergence hb h.second,← L_eq] at eq
  change _ = _ - ∑ i, ∑ j, partialD i (fun y => D.B U y i j) x * partialD j U.z x
  rw [← eq,add_sub_cancel_right]
  simp only [L,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (mul_assoc _ _ _).symm

theorem Parameters.Solves.linear_first (h : D.Solves U x)
    (ha : ContDiffAt ℝ 1 (D.A U) x) (k : SpatialIndex) :
    L (D.A U) (partialD k U.f) x =
      partialD k (D.firstRhs U) x - ∑ i, ∑ j,
        tensorPartialDerivative k (D.A U) x i j * hess U.f x i j := by
  have hv : principalValue (D.A U) U.f =ᶠ[𝓝 x] -(D.firstRhs U) := by
    filter_upwards [h.trace] with y hy
    rw [L_eq] at hy
    exact (neg_eq_iff_eq_neg.mp hy)
  have p : partialD k (principalValue (D.A U) U.f) x = -partialD k (D.firstRhs U) x := by
    unfold partialD
    rw [hv.fderiv_eq,fderiv_neg]
    rfl
  rw [principalValue_derivative _ _ ha h.first] at p
  rw [L_eq]
  change -_ = _ - ∑ i, ∑ j,
    partialD k (fun y => D.A U y i j) x * partialD i (partialD j U.f) x
  linarith only [p]

end JSPPenrose.FixedProfileJet.Exterior
