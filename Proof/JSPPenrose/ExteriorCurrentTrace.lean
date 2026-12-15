import JSPPenrose.ExteriorCurrent
import JSPPenrose.ExteriorRaySlope

/-! Normalized divergence of the combined energy current at a flat, zero-height end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.error_zero :
    Tendsto (fun i => ((R.a i)⁻¹)^2 * D.principalError (R.u i) (R.x i)) atTop (𝓝 0) := by
  simp only [Parameters.principalError,Finset.mul_sum]
  apply sum_zero
  intro j
  apply sum_zero
  intro k
  obtain ⟨c,hc⟩ := R.dA j j k
  have h := hc.mul (R.gradW_small.apply_nhds k)
  rw [Pi.zero_apply,mul_zero] at h
  refine h.congr fun i => ?_
  rw [Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_left_smul (B : CovariantTensor) (p : CartesianPoint) (a : ℝ) :
    pair (a • B) p p = a * pair B p p := by
  simp only [pair,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem Ray.flux_energy (ht : R.t = 0) :
    Tendsto (fun i => ((R.a i)⁻¹)^2 * (D.reference *
      pair (D.B (R.u i) (R.x i)) (grad (R.u i).z (R.x i)) (grad (R.u i).z (R.x i))))
      atTop (𝓝 (∑ j, (1 * R.p j)^2)) := by
  have h := (pair_limit R.B_limit R.zgrad).const_mul D.reference
  rw [fluxMat,mat_flat,pair_left_smul,pair_flat,ht,Parameters.reference,
    ← mul_assoc,inv_mul_cancel₀ (factor_flat _ _ _).ne',one_mul] at h
  simp only [one_mul]
  refine h.congr fun i => ?_
  rw [pair_smul_both,mul_left_comm,Parameters.reference]

theorem Ray.divergence_limit (ht : R.t = 0) :
    Tendsto (fun i => ((R.a i)⁻¹)^2 * spatialDivergence (D.current (R.u i)) (R.x i))
      atTop (𝓝 ((∑ k, 2 * ∑ j, (R.T j k)^2) + ∑ j, (1 * R.p j)^2)) := by
  have hz : Tendsto (fun i => (R.u i).z (R.x i)) atTop (𝓝 0) := by
    rw [← ht]
    exact R.state.snd_nhds.fst_nhds
  have he := R.slope_limit.add R.error_zero
  have hv := (R.flux_energy ht).add ((hz.const_mul D.reference).mul R.source)
  rw [add_zero] at he
  rw [mul_zero,zero_mul,add_zero] at hv
  refine (he.add hv).congr' ?_
  filter_upwards [R.solves,R.regular] with i h hr
  rw [current_trace h hr.1 hr.2.1]
  ring

end JSPPenrose.FixedProfileJet.Exterior
