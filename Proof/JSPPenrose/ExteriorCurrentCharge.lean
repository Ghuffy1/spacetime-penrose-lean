import JSPPenrose.ExteriorCurrentTrace

/-! The cost including the radially weighted current is of second order at the normalization scale. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.current_limit {z : ℝ}
    (hz : Tendsto (fun i => R.m i * (R.u i).z (R.x i)) atTop (𝓝 z)) :
    Tendsto (fun i => (R.m i * (R.a i)⁻¹) • D.current (R.u i) (R.x i)) atTop
      (𝓝 ((D.reference*z) • (fluxMat D.n D.hn (flat R.t) *ᵥ R.p))) := by
  have hW := scaled_flux_limit (B:=fun i => D.A (R.u i)) (x:=R.x) (v:=fun i => W (R.u i).f)
    (a:=fun i => R.m i * (R.a i)⁻¹) R.coefficient (R.gradW_limit R.weighted)
  have hZ := scaled_flux_limit (B:=fun i => D.B (R.u i)) (x:=R.x) (v:=fun i => (R.u i).z)
    (a:=fun i => (R.a i)⁻¹) R.B_limit R.zgrad
  have h := hW.add ((hz.const_mul D.reference).smul hZ)
  rw [Matrix.mulVec_zero,zero_add] at h
  refine h.congr fun i => ?_
  rw [Parameters.current,smul_add,smul_smul,smul_smul]
  congr 2
  ring

theorem Ray.cost_limit :
    Converges (fun i => ((R.a i)⁻¹)^2 * D.cost (R.u i) (R.x i)) := by
  have h := (R.source.abs.add (R.zgrad.norm.pow 2)).add (R.fhess.norm.pow 2)
  refine ⟨_,h.congr fun i => ?_⟩
  rw [Parameters.cost,norm_smul,norm_smul,abs_mul,abs_of_nonneg (sq_nonneg _),
    mul_pow,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem Ray.charge_limit {z : ℝ}
    (hx : ∀ i, R.m i = ‖R.x i‖)
    (hz : Tendsto (fun i => R.m i * (R.u i).z (R.x i)) atTop (𝓝 z)) :
    Converges (fun i => ((R.a i)⁻¹)^2 * D.charge (R.u i) (R.x i)) := by
  refine (R.cost_limit.add (cv ((R.current_limit hz).norm.pow 2))).congr ?_
  filter_upwards with i
  rw [Parameters.charge,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hx i]
  ring

end JSPPenrose.FixedProfileJet.Exterior
