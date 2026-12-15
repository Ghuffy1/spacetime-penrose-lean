import JSPPenrose.ExteriorRayLimits

/-! The covariant and coordinate Hessians have the same normalized limit. The normalized nonlinear source converges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.covariant :
    Tendsto (fun i => (R.a i)⁻¹ • coordinateHessian (R.u i).g (R.u i).f (R.x i))
      atTop (𝓝 R.T) := by
  apply tensor_limit
  intro j l
  have z : Tendsto (fun i => ∑ k, gamma (R.u i).g (R.x i) k j l *
      ((R.a i)⁻¹ * grad (R.u i).f (R.x i) k)) atTop (𝓝 0) := by
    apply sum_zero
    intro k
    simpa only [Pi.zero_apply,zero_mul,Pi.smul_apply,smul_eq_mul] using (R.christ k j l).mul (R.first.apply_nhds k)
  have h := (entry R.fhess j l).sub z
  rw [sub_zero] at h
  refine h.congr fun i => ?_
  simp only [Matrix.smul_apply,smul_eq_mul,coordinateHessian,mul_sub,Finset.mul_sum]
  apply congrArg₂ (·-·) rfl
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

theorem Ray.source :
    Tendsto (fun i => ((R.a i)⁻¹)^2 * D.secondRhs (R.u i) (R.x i))
      atTop (𝓝 (D.δ * energy D.n D.hn (flat R.t) R.p R.T)) := by
  have he := energy_limit D.n D.hn R.state R.zgrad R.covariant
  have h := (he.const_mul D.δ).add (D.remainder_limit R.state R.first R.qzero R.rzero)
  rw [add_zero] at h
  refine h.congr fun i => ?_
  unfold Parameters.secondRhs
  rw [inv_pow,← div_eq_inv_mul,D.normalize_source]
  rfl

end JSPPenrose.FixedProfileJet.Exterior
