import JSPPenrose.ExteriorSecondChain
import JSPPenrose.ExteriorRegularComposition

/-! A smooth scalar correction with vanishing linearization contributes little-o terms at twice the background rate, also after differentiation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian Bornology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {d : SpatialPoint → ℝ} {p q : ℝ}
variable {f : SpatialPoint → E} {g : SpatialPoint → F}
  {a : E} {b : F}

theorem SlowRate.clm {T : SpatialPoint → E →L[ℝ] F}
    (h : SlowRate d p T) (k : SlowRate d q f) :
    SlowRate d (p+q) (fun x => T x (f x)) := by
  have hc : ContDiff ℝ 1 (fun z : (E →L[ℝ] F) × E => z.1 z.2) :=
    contDiff_fst.clm_apply contDiff_snd
  have hh := (h.jet.prod k.jet).map hc.contDiffAt
  change SlowJet d (fun x y => (‖x‖^p • T y) (‖x‖^q • f y)) ((0:E →L[ℝ] F) 0) at hh
  rw [zero_apply] at hh
  apply hh.congr
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  apply Eventually.of_forall
  intro y
  simp only [smul_apply,map_smul,smul_smul,Real.rpow_add hx,mul_comm]

variable {U : Fields} {D : Parameters}

theorem RegularEnd.correction (h : RegularEnd U D (1/2))
    (hs : ∀ i, SlowRate (fun y => ‖y‖) (1/2+1)
      (fun y => fderiv ℝ U.state y (spatialDirection i)))
    {T : State → ℝ} (ht : ContDiffAt ℝ 3 T (flat 0)) (hz : fderiv ℝ T (flat 0) = 0)
    (i : SpatialIndex) :
    SlowRate (fun y => ‖y‖) 2 (partialD i (T ∘ U.state)) := by
  have hc := ht.fderiv_right (m:=1) (by norm_num)
  have hf := h.value.smooth_zero h.state hc hz
  have hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ (fderiv ℝ T ∘ U.state) x := by
    filter_upwards [h.solves,h.state.eventually (hc.eventually (by norm_num))] with x hx hu
    exact (hu.differentiableAt one_ne_zero).comp x (hx.state_C1.differentiableAt one_ne_zero)
  have hk := SlowRate.radial (f:=fderiv ℝ T ∘ U.state) (d:=fun y => ‖y‖) hf
    (Eventually.of_forall fun _ => le_of_eq (abs_of_nonneg (norm_nonneg _))) hd (h.derivative_rate hc)
  have hl := hk.clm (hs i)
  rw [show (1:ℝ)/2+(1/2+1)=2 by norm_num] at hl
  apply hl.congr
  filter_upwards [h.solves,h.state.eventually (ht.eventually (by norm_num))] with x hx hu
  unfold partialD
  rw [fderiv_comp x (hu.differentiableAt (by norm_num)) (hx.state_C1.differentiableAt one_ne_zero)]
  rfl

end JSPPenrose.FixedProfileJet.Exterior
