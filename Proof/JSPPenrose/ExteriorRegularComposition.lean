import JSPPenrose.ExteriorStateRate
import JSPPenrose.ExteriorMetricEntry

/-! First-order estimates for smooth functions of the state and the higher decay of the differentiated remainder. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {D : Parameters} {U : Fields} {q : ℝ}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : State → F}

theorem RegularEnd.derivative_rate (h : RegularEnd U D q)
    (ht : ContDiffAt ℝ 1 T (flat 0)) (i : SpatialIndex) :
    EndSmall (q+1) (fun x => fderiv ℝ (T ∘ U.state) x (spatialDirection i)) := by
  have hd := h.derivative i
  have hc : Continuous (fun t : (State →L[ℝ] F) × State => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  have h₁ := (ht.continuousAt_fderiv one_ne_zero).tendsto.comp h.state
  unfold EndSmall at *
  have h₂ := (hc.tendsto _).comp (h₁.prodMk_nhds hd)
  change Tendsto _ _ (𝓝 (fderiv ℝ T (flat 0) 0)) at h₂
  rw [map_zero] at h₂
  refine h₂.congr' ?_
  filter_upwards [h.solves,h.state.eventually (ht.eventually (by norm_num))] with x hx htx
  rw [fderiv_comp x (htx.differentiableAt one_ne_zero)
    (hx.state_C1.differentiableAt one_ne_zero)]
  simp only [Function.comp_apply,ContinuousLinearMap.comp_apply,map_smul]

theorem RegularEnd.entry_error (h : RegularEnd U D q) (k i j : SpatialIndex) :
    EndSmall (q+(q+1)) (partialD k (nonlinearEntry D.n D.hn i j ∘ U.state)) :=
  small_chain h.state h.value (h.solves.mono fun _ hx => hx.state_C1.differentiableAt one_ne_zero)
    (h.derivative k) ((entry_smooth _ _ _ _).of_le (by simp)) (entry_differential _ _ _ _)

theorem RegularEnd.gradZ (h : RegularEnd U D q) (i : SpatialIndex) :
    EndSmall (q+1) (fun y => grad U.z y i) := by
  apply (h.derivative i).mono
  filter_upwards [h.solves] with x hx
  rw [hx.state_derivative,Prod.norm_def,Prod.norm_def]
  exact le_max_of_le_right (le_max_left _ _)

theorem RegularEnd.coefficient (h : RegularEnd U D q) :
    EndSmall q (fun y => D.B U y - (4:ℝ) • (1:CovariantTensor)) := by
  rw [← flux_flat D.n D.hn]
  exact h.value.smooth h.state ((coefficients_smooth D.n D.hn 0).2.2.2.of_le (by simp))

theorem physical_flat (n : ℝ) (hn : 0 < n) (i j : SpatialIndex) :
    physicalEntry n hn i j (flat 0) = (1:CovariantTensor) i j := by
  simp [physicalEntry,ht_flat,show slopeEntry i (flat 0) = 0 from rfl,
    show baseEntry i j (flat 0) = (1:CovariantTensor) i j from rfl]

end JSPPenrose.FixedProfileJet.Exterior
