import JSPPenrose.ExteriorCurvatureTail

/-! Identify the flux of the full Christoffel current at a first-order asymptotically Euclidean end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open MeasureTheory Bornology

variable {g : TensorField} {q a : ℝ}

theorem FirstOrderEnd.current_smooth (h : FirstOrderEnd g q a) {x : SpatialPoint}
    (hx : a < ‖x‖) : ContDiffAt ℝ (⊤:ℕ∞) (scalarCurvatureFluxVector g) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_scalarCurvatureFluxVector
    (h.smooth x hx) (h.invertible x hx) i

theorem FirstOrderEnd.identity (h : FirstOrderEnd g q a) {x : SpatialPoint}
    (hx : a < ‖x‖) :
    coordinateScalarCurvature g x = spatialDivergence (scalarCurvatureFluxVector g) x +
      scalarCurvatureQuadraticRemainder g x := by
  rw [scalarCurvature_eq_divergence_add_remainder (h.smooth x hx) (h.invertible x hx)]
  congr 1
  have hd := (h.current_smooth hx).differentiableAt (by simp)
  unfold spatialDivergence scalarCurvatureDivergence
  apply Finset.sum_congr rfl
  intro i _
  unfold partialDerivative
  rw [fderiv_apply hd i]
  rfl

theorem FirstOrderEnd.limit (h : FirstOrderEnd g q a) {E : ℝ}
    (he : Tendsto (admEnergyFlux g) atTop (𝓝 E)) :
    Tendsto (fun r => coordinateSphereIntegral r (radialContraction (scalarCurvatureFluxVector g)))
      atTop (𝓝 (E * (16*Real.pi))) := by
  obtain ⟨R,hR,C,_,hb⟩ := h.quadratic_powers
  have hl := coordinateSphereIntegral_tendsto_zero_of_power_decay
    (fun x => scalarCurvatureFluxIntegrand g x - energyFluxIntegrand g x)
    (2*q+1) C R (by linarith [h.rate]) (h.radius.trans_le ((max_le_iff.mp hR).1))
    (fun x hx => (hb x hx).2)
  have hf : ContinuousOn (scalarCurvatureFluxIntegrand g) {x | a < ‖x‖} := by
    intro x hx
    exact (continuousAt_radialContraction
      (fun i => (contDiffAt_scalarCurvatureFluxVector (h.smooth x hx) (h.invertible x hx) i).continuousAt)
      (norm_pos_iff.mp (h.radius.trans hx))).continuousWithinAt
  have hg : ContinuousOn (energyFluxIntegrand g) {x | a < ‖x‖} := by
    have eq : energyFluxIntegrand g =
        fun y => ∑ i, energyFluxVector g y i * (y i / ‖y‖) :=
      funext fun y => energyFluxIntegrand_eq_vector g y
    rw [eq]
    intro x hx
    exact (continuousAt_radialContraction
      (fun i => (contDiffAt_energyFluxVector (h.smooth x hx) i).continuousAt)
      (norm_pos_iff.mp (h.radius.trans hx))).continuousWithinAt
  have ht := hl.add (he.mul_const (16*Real.pi))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop a] with r hr
  have hr₀ := h.radius.trans hr
  rw [coordinateSphereIntegral_sub r _ _ (integrable_on_coordinateSphere hf hr₀ hr)
    (integrable_on_coordinateSphere hg hr₀ hr),admEnergyFlux,div_mul_cancel₀ _ (by positivity),
    sub_add_cancel]
  rfl

end JSPPenrose.FixedProfileJet.Exterior
