import JSPPenrose.ExteriorRayStrength

/-! Vanishing of the weighted differential of the squared first covector on a normalized sequence. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.gradW_limit {wgt : ℕ → ℝ}
    (hwgt : Tendsto (fun i => wgt i • grad (R.u i).f (R.x i)) atTop (𝓝 0)) :
    Tendsto (fun i => (wgt i * (R.a i)⁻¹) • grad (W (R.u i).f) (R.x i)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have z : Tendsto (fun i => ∑ k, 2 * (wgt i * grad (R.u i).f (R.x i) k) *
      ((R.a i)⁻¹ * hess (R.u i).f (R.x i) j k)) atTop (𝓝 0) := by
    apply sum_zero
    intro k
    have h := ((hwgt.apply_nhds k).const_mul 2).mul (entry R.fhess j k)
    simpa only [Pi.zero_apply,mul_zero,zero_mul,Pi.smul_apply,Matrix.smul_apply,smul_eq_mul] using h
  refine z.congr' ?_
  filter_upwards [R.solves] with i hi
  simp only [Pi.smul_apply,smul_eq_mul,grad_W hi.first,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem Ray.gradW_small :
    Tendsto (fun i => (R.a i)⁻¹ • grad (W (R.u i).f) (R.x i)) atTop (𝓝 0) := by
  have h : Tendsto (fun i => (1:ℝ) • grad (R.u i).f (R.x i)) atTop (𝓝 0) := by
    simp only [one_smul]
    exact tendsto_pi_nhds.mpr R.unscaled
  simpa only [one_mul] using R.gradW_limit h

theorem Ray.B_limit :
    Tendsto (fun i => D.B (R.u i) (R.x i)) atTop (𝓝 (fluxMat D.n D.hn (flat R.t))) :=
  (coefficients_smooth D.n D.hn R.t).2.2.2.continuousAt.tendsto.comp R.state

theorem scaled_flux_limit {B : ℕ → TensorField} {b : CovariantTensor}
    {v : ℕ → SpatialPoint → ℝ} {x : ℕ → SpatialPoint} {p : CartesianPoint} {a : ℕ → ℝ}
    (hb : Tendsto (fun i => B i (x i)) atTop (𝓝 b))
    (hv : Tendsto (fun i => a i • grad (v i) (x i)) atTop (𝓝 p)) :
    Tendsto (fun i => a i • coordinateFlux (B i) (v i) (x i)) atTop (𝓝 (b *ᵥ p)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have t : Tendsto (fun i => ∑ k, B i (x i) j k * (a i * grad (v i) (x i) k)) atTop
      (𝓝 (∑ k, b j k * p k)) :=
    tendsto_finsetSum _ fun k _ => (entry hb j k).mul (hv.apply_nhds k)
  refine t.congr fun i => ?_
  simp only [Pi.smul_apply,smul_eq_mul,coordinateFlux,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end JSPPenrose.FixedProfileJet.Exterior
