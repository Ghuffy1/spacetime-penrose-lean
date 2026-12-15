import JSPPenrose.ExteriorRayConnection
import JSPPenrose.ExteriorRaySource

/-! Finite limits of the normalized principal operators on the differentiated first field and on the second field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.Lfirst (v : SpatialIndex) :
    Converges (fun i => ((R.a i)⁻¹)^2 * L (D.A (R.u i)) (partialD v (R.u i).f) (R.x i)) := by
  have h : Converges (fun i => ∑ j, ∑ k, (R.a i)⁻¹ *
      tensorPartialDerivative v (D.A (R.u i)) (R.x i) j k *
      ((R.a i)⁻¹ * hess (R.u i).f (R.x i) j k)) := by
    apply Converges.sum
    intro j
    apply Converges.sum
    intro k
    exact (R.dA v j k).mul (cv (entry R.fhess j k))
  refine ((R.first_rhs v).sub h).congr ?_
  filter_upwards [R.solves,R.regular] with i hi hr
  rw [hi.linear_first hr.1,mul_sub]
  apply congrArg₂ (·-·) rfl
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Ray.Lsecond :
    Converges (fun i => ((R.a i)⁻¹)^2 * L (D.A (R.u i)) (R.u i).z (R.x i)) := by
  have h : Converges (fun i => ∑ j, ∑ k, (R.a i)⁻¹ *
      tensorPartialDerivative j (D.B (R.u i)) (R.x i) j k *
      ((R.a i)⁻¹ * grad (R.u i).z (R.x i) k)) := by
    apply Converges.sum
    intro j
    apply Converges.sum
    intro k
    exact (R.dB j j k).mul (cv (R.zgrad.apply_nhds k))
  obtain ⟨b,hb⟩ := (cv R.source).sub h
  have hp := factor_flat D.n D.hn R.t
  refine ⟨_,(hb.div R.multiplier hp.ne').congr' ?_⟩
  filter_upwards [R.solves,R.regular,R.multiplier.eventually (Ioi_mem_nhds hp)] with i hi hr hf
  rw [Pi.div_apply,div_eq_iff (ne_of_gt hf),mul_assoc,mul_comm (L _ _ _),hi.linear_second hr.2.1,mul_sub]
  apply congrArg₂ (·-·) rfl
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

end JSPPenrose.FixedProfileJet.Exterior
