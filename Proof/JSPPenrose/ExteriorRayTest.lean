import JSPPenrose.ExteriorRayLimits
import JSPPenrose.ExteriorComparison

/-! The large parameter eliminates the small gradient correction in the normalized comparison differential. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.test_limit (s : ℝ) :
    Tendsto (fun i => (R.a i)⁻¹ • grad (test (R.u i).f (R.u i).z s (R.m i)) (R.x i))
      atTop (𝓝 (s • R.p)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have z : Tendsto (fun i => ∑ k, 2 * (R.m i * grad (R.u i).f (R.x i) k) *
      ((R.a i)⁻¹ * hess (R.u i).f (R.x i) j k)) atTop (𝓝 0) := by
    apply sum_zero
    intro k
    have h := ((R.weighted.apply_nhds k).const_mul 2).mul (entry R.fhess j k)
    simpa only [Pi.zero_apply,mul_zero,zero_mul,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul] using h
  have h := ((R.zgrad.apply_nhds j).const_mul s).add z
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [R.solves] with i hi
  simp only [Pi.smul_apply,smul_eq_mul,grad_test hi.first hi.second,mul_add,Finset.mul_sum]
  apply congrArg₂ (·+·) (mul_left_comm _ _ _)
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Ray.test_pair (s : ℝ) :
    Tendsto (fun i => ((R.a i)⁻¹)^2 * pair (D.A (R.u i) (R.x i))
      (grad (test (R.u i).f (R.u i).z s (R.m i)) (R.x i))
      (grad (test (R.u i).f (R.u i).z s (R.m i)) (R.x i)))
        atTop (𝓝 (∑ j, (s * R.p j)^2)) := by
  have h := pair_limit R.coefficient (R.test_limit s)
  rw [pair_flat] at h
  exact h.congr fun _ => pair_smul_both _ _ _

end JSPPenrose.FixedProfileJet.Exterior
