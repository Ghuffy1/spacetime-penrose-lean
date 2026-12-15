import JSPPenrose.ExteriorRayEquations
import JSPPenrose.ExteriorRayTest

/-! The normalized comparison operator converges to a sum of squares of both normalized jets. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

variable {D : Parameters} (R : Ray D)

theorem Ray.unscaled (k : SpatialIndex) :
    Tendsto (fun i => grad (R.u i).f (R.x i) k) atTop (𝓝 0) := by
  have h : Continuous (fun y : State => y.2.2 k) := by fun_prop
  exact (h.tendsto _).comp R.state

theorem Ray.column (k : SpatialIndex) :
    Tendsto (fun i => (R.a i)⁻¹ • grad (partialD k (R.u i).f) (R.x i))
      atTop (𝓝 (fun j => R.T j k)) :=
  tendsto_pi_nhds.mpr fun j => entry R.fhess j k

theorem Ray.slope_limit :
    Tendsto (fun i => ((R.a i)⁻¹)^2 * L (D.A (R.u i)) (W (R.u i).f) (R.x i))
      atTop (𝓝 (∑ k, 2 * ∑ j, (R.T j k)^2)) := by
  have u (k : SpatialIndex) : Tendsto (fun i => ((R.a i)⁻¹)^2 *
      (2 * (grad (R.u i).f (R.x i) k * L (D.A (R.u i)) (partialD k (R.u i).f) (R.x i) +
        pair (D.A (R.u i) (R.x i)) (grad (partialD k (R.u i).f) (R.x i))
          (grad (partialD k (R.u i).f) (R.x i))))) atTop (𝓝 (2 * ∑ j, (R.T j k)^2)) := by
    obtain ⟨b,hb⟩ := R.Lfirst k
    have h := (((R.unscaled k).mul hb).add (pair_limit R.coefficient (R.column k))).const_mul 2
    rw [zero_mul,zero_add,pair_flat] at h
    refine h.congr fun i => ?_
    rw [pair_smul_both]
    ring
  refine (tendsto_finsetSum _ (fun k _ => u k)).congr' ?_
  filter_upwards [R.solves] with i hi
  rw [L_W _ hi.first,Finset.mul_sum]

theorem Ray.strength_limit (s : ℝ) :
    Tendsto (fun i => ((R.a i)⁻¹)^2 *
      strength (D.A (R.u i)) (R.u i).f (R.u i).z s (R.m i) (R.x i))
      atTop (𝓝 ((∑ k, 2 * ∑ j, (R.T j k)^2) + ∑ j, (s * R.p j)^2)) := by
  obtain ⟨b,hb⟩ := R.Lsecond
  have hv : Tendsto (fun i => (R.m i)⁻¹) atTop (𝓝 0) := R.large.inv_tendsto_atTop
  have h := ((((hv.mul_const s).mul hb).add R.slope_limit).add (R.test_pair s))
  rw [zero_mul,zero_mul,zero_add] at h
  refine h.congr fun i => ?_
  unfold strength
  ring

end JSPPenrose.FixedProfileJet.Exterior
