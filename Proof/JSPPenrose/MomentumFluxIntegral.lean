import JSPPenrose.MomentumFluxTail
import JSPPenrose.SphereDecay

/-! Limiting momentum flux in terms of the integral of the flat momentum density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

variable {A H : Field} {σ : ℝ}

theorem flux_row_continuous (h : Regular H) (i : I) {r : ℝ} (hr : 0 < r) :
    ContinuousOn (radialContraction (fluxRows H i)) {x : E | r < ‖x‖} := by
  intro x hx
  exact (continuousAt_radialContraction (field := fluxRows H i)
    (fun j => (h.trace 1 i j).continuous.continuousAt)
    (norm_pos_iff.mp (hr.trans hx))).continuousWithinAt

theorem DecayPair.radial_continuous (h : DecayPair A H σ) (i : I) :
    ∃ r : ℝ, 0 < r ∧ ContinuousOn
      (momentumFluxIntegrand (toTensor (restore A)) (toTensor H) i)
      {x : E | r < ‖x‖} := by
  obtain ⟨r,hr,hd⟩ := h.det_tail
  refine ⟨r,hr,?_⟩
  intro x hx
  have ht : ContinuousAt (tensorTrace (toTensor (restore A)) (toTensor H)) x :=
    (DifferentiableAt.fun_sum (u := Finset.univ) (A := fun l => raiseRow (restore A) l (H l))
      fun l _ => (row_differentiable (restored_regular h.metric) (hd x hx) l
        (h.tensor l))).continuousAt
  have he (j : I) := (h.tensor i j).continuous.continuousAt.sub
    (ht.mul ((restored_regular h.metric i j).continuous.continuousAt))
  exact (continuousAt_radialContraction (field := fun z j => H i j z -
    tensorTrace (toTensor (restore A)) (toTensor H) z * restore A i j z)
    he (norm_pos_iff.mp (hr.trans hx))).continuousWithinAt

theorem DecayPair.momentum_integral_limit (h : DecayPair A H σ) (i : I)
    (hi : Integrable (linearMomentum H i)) :
    Tendsto (admMomentumFlux (toTensor (restore A)) (toTensor H) i) atTop
      (𝓝 ((∫ x, linearMomentum H i x) / (8 * Real.pi))) := by
  obtain ⟨C,_,s,hs,hb⟩ := h.flux_tail i
  have hu := coordinateSphereIntegral_tendsto_zero_of_power_decay _ _ _ _
    (by linarith [h.rate] : 2 < σ+σ+1) (one_pos.trans_le hs) hb
  obtain ⟨r,hr,hc⟩ := h.radial_continuous i
  have hv := hu.add (fluxRows_limit h.tensor i hi)
  rw [zero_add] at hv
  apply Tendsto.div_const _ _
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop r] with t ht
  rw [coordinateSphereIntegral_sub t _ _
    (integrable_on_coordinateSphere hc (hr.trans ht) ht)
    (integrable_on_coordinateSphere (flux_row_continuous h.tensor i hr) (hr.trans ht) ht),
    sub_add_cancel]

end JSPPenrose.RestCorrection
