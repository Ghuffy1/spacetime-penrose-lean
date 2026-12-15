import JSPPenrose.ExteriorStateRate
import JSPPenrose.ExteriorSmallProducts
import JSPPenrose.LaplacianRadialFlux
import JSPPenrose.ConformalEnergyFlux
import JSPPenrose.DecayPowers

/-! The products in the conformal ADM flux formula are little-o of inverse area. -/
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

theorem small_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : SpatialPoint → X} (h : EndSmall q f) : EndSmall q (fun z => ‖f z‖) :=
  h.mono (Eventually.of_forall (fun z => (norm_norm (f z)).le))

theorem small_scalar (hu : DerivativeDecay 2 q (fun z => u z - 1)) (hq : 1/2 < q) :
    EndSmall (1/2) (fun z => u z - 1) ∧ EndSmall (1/2+1) (fderiv ℝ u) := by
  obtain ⟨C,_,R,_,hb⟩ := hu
  constructor
  · apply small_of_bound (C:=C) hq
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
    simpa only [radial,norm_iteratedFDeriv_zero,Nat.cast_zero,add_zero] using hb 0 (by decide) x hx
  apply small_of_bound (C:=C) (add_lt_add_left hq 1)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  simpa only [radial,norm_iteratedFDeriv_one,Nat.cast_one,fderiv_sub_const] using hb 1 (by decide) x hx

theorem small_inverse (hg : TensorDecay 2 q (fun z => G z - 1)) (hq : 1/2 < q) :
    EndSmall (1/2) (fun z => weightedInverseMetric G z - 1) := by
  have hs := (metric_first_order_small hg hq).1
  have ht : Tendsto G (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using (hs.zero (by norm_num)).add_const (1:CovariantTensor)
  let T := fun A : CovariantTensor => Real.sqrt A.det • A⁻¹
  have hT : ContDiffAt ℝ ∞ T 1 := by
    have hentry (i j : SpatialIndex) : ContDiffAt ℝ ∞ (fun A : CovariantTensor => A i j) 1 :=
      (tensorEntryMap i j).contDiff.contDiffAt
    exact ((ParametricConstraints.tensorDet_contDiffAt (metric:=id) hentry).sqrt
      (by simp)).smul (inv_smooth (g:=id) contDiffAt_id (by simp))
  have he : T 1 = 1 := by simp [T]
  have h := hs.smooth ht (hT.of_le (by simp))
  rw [he] at h
  exact h

theorem small_radial (hg : TensorDecay 2 q (fun z => G z - 1))
    (hu : DerivativeDecay 2 q (fun z => u z - 1)) (hq : 1/2 < q) :
    EndSmall 2 (fun z => radialContraction (laplacianFluxVector G u) z - radialDerivative u z) := by
  have h := ((small_norm (small_inverse hg hq)).mul
    (small_norm (small_scalar hu hq).2)).const_mul 9
  rw [show (1:ℝ)/2+(1/2+1) = 2 by norm_num] at h
  apply h.mono
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0:ℝ)] with z hz
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 9 * (‖weightedInverseMetric G z - 1‖ *
    ‖fderiv ℝ u z‖)),← mul_assoc]
  exact norm_laplacianFluxVector_sub_radialDerivative_le G u z hz

theorem small_smul_flux (hg : TensorDecay 2 q (fun z => G z - 1))
    (hu : DerivativeDecay 2 q (fun z => u z - 1)) (hq : 1/2 < q)
    (hs : ∀ᶠ z in cocompact SpatialPoint, DifferentiableAt ℝ G z ∧ DifferentiableAt ℝ u z) :
    EndSmall 2 (fun z => energyFluxIntegrand (fun y => u y • G y) z -
      energyFluxIntegrand G z + 2 * radialDerivative u z) := by
  obtain ⟨hg₀,hg₁⟩ := metric_first_order_small hg hq
  obtain ⟨hu₀,hu₁⟩ := small_scalar hu hq
  have h := (((small_norm hu₀).mul (small_norm hg₁)).add
    ((small_norm hg₀).mul (small_norm hu₁))).const_mul 18
  rw [show (1:ℝ)/2+(1/2+1) = 2 by norm_num] at h
  apply h.mono
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (0:ℝ),hs] with z hz h₁
  exact (norm_energyFluxIntegrand_smul_remainder_le h₁.1 h₁.2 hz).trans
    (by rw [mul_comm ‖fderiv ℝ u z‖]; exact le_of_eq (Real.norm_of_nonneg (by positivity)).symm)

end JSPPenrose.BrayHalf.Diffuse.Capacity
