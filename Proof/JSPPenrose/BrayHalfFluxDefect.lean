import JSPPenrose.BrayHalfSmallFlux

/-! The conformal mass error on large coordinate spheres vanishes. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Diffuse.Capacity
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped ContDiff Matrix.Norms.Elementwise
open CompactFlatHessian
variable {G A : TensorField} {L : SpatialPoint → SpatialPoint}
  {u : SpatialPoint → ℝ} {x z : SpatialPoint} {B R q r : ℝ}
open FixedProfileJet.Exterior

def fluxDefect (G : TensorField) (u : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  energyFluxIntegrand (fun y => u y ^ 4 • G y) z - energyFluxIntegrand G z +
    8 * radialContraction (laplacianFluxVector G u) z

theorem small_defect (hg : TensorDecay 2 q (fun z => G z - 1))
    (hu : DerivativeDecay 2 q (fun z => u z - 1)) (hq : 1/2 < q)
    (hs : ∀ z : SpatialPoint, R < ‖z‖ → ContDiffAt ℝ 2 G z ∧ ContDiffAt ℝ 2 u z) :
    EndSmall 2 (fluxDefect G u) := by
  have hq' : 0 ≤ q := by linarith only [hq]
  have hsu (z : SpatialPoint) (hz : R < ‖z‖) := (hs z hz).2
  have h₄ := hu.pow_sub_one hq' R hsu 4
  have h₃ := hu.pow_sub_one hq' R hsu 3
  have h₁ : EndSmall 2 (fun z => (u z ^ 3 - 1) * radialDerivative u z) := by
    have h₂ : EndSmall (1/2+1) (radialDerivative u) := by
      apply ((small_norm (small_scalar hu hq).2).const_mul 3).mono
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0:ℝ)] with z hz
      exact (norm_radialDerivative_le u z hz).trans
        (le_of_eq (Real.norm_of_nonneg (by positivity)).symm)
    have h := (small_scalar h₃ hq).1.mul h₂
    rwa [show (1:ℝ)/2+(1/2+1) = 2 by norm_num] at h
  have hs' : ∀ᶠ z in cocompact SpatialPoint, DifferentiableAt ℝ G z ∧
      DifferentiableAt ℝ (fun y => u y ^ 4) z := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
    exact ⟨(hs z hz).1.differentiableAt (by norm_num),((hs z hz).2.pow 4).differentiableAt
      (by norm_num)⟩
  refine (((small_smul_flux hg h₄ hq hs').add
    ((small_radial hg hu hq).const_mul 8)).sub (h₁.const_mul 8)).congr ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with z hz
  rw [fluxDefect,radialDerivative_pow ((hs z hz).2.differentiableAt (by norm_num)) 4]
  norm_num
  ring

theorem defect_limit (hg : TensorDecay 2 q (fun z => G z - 1))
    (hu : DerivativeDecay 2 q (fun z => u z - 1)) (hq : 1/2 < q)
    (hs : ∀ z : SpatialPoint, R < ‖z‖ → ContDiffAt ℝ 2 G z ∧ ContDiffAt ℝ 2 u z) :
    Tendsto (fun r => coordinateSphereIntegral r (fluxDefect G u)) atTop (𝓝 0) := by
  apply coordinateSphereIntegral_tendsto_zero_of_scaled_limit
  simpa only [EndSmall,smul_eq_mul,Real.rpow_two] using small_defect hg hu hq hs

theorem energy_cont {x : SpatialPoint} (hs : ContDiffAt ℝ ∞ G x) (hx : 0 < ‖x‖) :
    ContinuousAt (energyFluxIntegrand G) x := by
  have hc := continuousAt_radialContraction
    (fun i => (contDiffAt_energyFluxVector hs i).continuousAt) (norm_pos_iff.mp hx)
  have he : energyFluxIntegrand G = radialContraction (energyFluxVector G) :=
    funext (energyFluxIntegrand_eq_vector _)
  rw [he]
  exact hc

end JSPPenrose.BrayHalf.Diffuse.Capacity
