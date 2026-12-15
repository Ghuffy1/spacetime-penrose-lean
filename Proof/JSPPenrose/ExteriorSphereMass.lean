import JSPPenrose.ExteriorSmall
import JSPPenrose.LaplacianRadialFlux
import JSPPenrose.EnergyFluxLimit

/-! Integration of a pointwise ADM remainder. Only continuity of the three fluxes sufficiently far out is needed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open MeasureTheory Bornology

theorem continuous_energy {g : TensorField} {x : SpatialPoint} (hx : x ≠ 0)
    (hg : ContDiffAt ℝ 2 g x) : ContinuousAt (energyFluxIntegrand g) x := by
  have hd (k i j : SpatialIndex) :
      ContinuousAt (partialDerivative k (fun y => g y i j)) x := by
    have hf := (tensorEntryMap i j).contDiff.contDiffAt.comp x hg
    exact (hf.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
  have h (i : SpatialIndex) : ContinuousAt (fun y => energyFluxVector g y i) x :=
    tendsto_finsetSum _ fun j _ => (hd j i j).sub (hd i j j)
  have eq : energyFluxIntegrand g = radialContraction (energyFluxVector g) :=
    funext fun _ => energyFluxIntegrand_eq_vector _ _
  rw [eq]
  exact continuousAt_radialContraction (field:=energyFluxVector g) h hx

theorem sphere_mass {H g : TensorField} {v : SpatialPoint → ℝ}
    {s : ℝ} (hs : 0 < s) (hc : ∀ x : SpatialPoint, s < ‖x‖ →
      ContDiffAt ℝ 2 H x ∧ ContDiffAt ℝ 2 g x ∧ ContinuousAt v x)
    (h : EndSmall 2 (fun x => energyFluxIntegrand H x - energyFluxIntegrand g x + 2*v x)) :
    Tendsto (fun R => admEnergyFlux H R - admEnergyFlux g R +
      coordinateSphereIntegral R v / (8 * Real.pi)) atTop (𝓝 0) := by
  let W := fun x => energyFluxIntegrand H x - energyFluxIntegrand g x + 2*v x
  have h' : Tendsto (fun x => ‖x‖^2 * W x) (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [EndSmall,Real.rpow_two,smul_eq_mul,W] using h
  have ht := (coordinateSphereIntegral_tendsto_zero_of_scaled_limit W h').div_const (16*Real.pi)
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop s] with R hR
  have hh : ContinuousOn (energyFluxIntegrand H) {x | s < ‖x‖} := fun x hx =>
    (continuous_energy (norm_pos_iff.mp (hs.trans hx)) (hc x hx).1).continuousWithinAt
  have hg : ContinuousOn (energyFluxIntegrand g) {x | s < ‖x‖} := fun x hx =>
    (continuous_energy (norm_pos_iff.mp (hs.trans hx)) (hc x hx).2.1).continuousWithinAt
  have hv : ContinuousOn v {x | s < ‖x‖} := fun x hx => (hc x hx).2.2.continuousWithinAt
  have ha := integrable_on_coordinateSphere hh (hs.trans hR) hR
  have hb := integrable_on_coordinateSphere hg (hs.trans hR) hR
  have hd := integrable_on_coordinateSphere hv (hs.trans hR) hR
  unfold admEnergyFlux coordinateSphereIntegral W
  have hab : Integrable (fun d : SpatialUnitSphere =>
      energyFluxIntegrand H (R • (d:SpatialPoint)) - energyFluxIntegrand g (R • (d:SpatialPoint)))
      unitSphereArea := ha.sub hb
  rw [integral_add hab (hd.const_mul 2),integral_sub ha hb,integral_const_mul]
  ring

end JSPPenrose.FixedProfileJet.Exterior
