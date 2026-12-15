import JSPPenrose.ExteriorRadialScale

/-! Little-o estimates in radial powers for vector-valued functions on the Euclidean end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev CompactFlatHessian

open Bornology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : SpatialPoint → E} {g : SpatialPoint → F}
  {p q : ℝ}

def EndSmall (p : ℝ) (f : SpatialPoint → E) :=
  Tendsto (fun x => ‖x‖^p • f x) (cocompact SpatialPoint) (𝓝 0)

theorem small_iff : EndSmall p f ↔
    Tendsto (fun x => ‖x‖^p * ‖f x‖) (cocompact SpatialPoint) (𝓝 0) := by
  unfold EndSmall
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]

theorem small_of_bound {C : ℝ} (hp : p < q)
    (h : ∀ᶠ x in cocompact SpatialPoint, ‖f x‖ ≤ C * radial q x) : EndSmall p f := by
  have l := (radial_zero (sub_pos.mpr hp)).const_mul C
  rw [mul_zero] at l
  apply small_iff.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_ l
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0,h] with x hx hh
  refine (mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (norm_nonneg _) p)).trans_eq ?_
  rw [radial,radial,mul_left_comm,← Real.rpow_add hx]
  congr 2
  ring

theorem EndSmall.congr (h : EndSmall p f) {u : SpatialPoint → E}
    (he : f =ᶠ[cocompact SpatialPoint] u) : EndSmall p u :=
  (show Tendsto _ _ _ from h).congr' (he.mono fun x hx => congrArg (‖x‖^p • ·) hx)

theorem EndSmall.mono (h : EndSmall p f)
    (he : ∀ᶠ x in cocompact SpatialPoint, ‖g x‖ ≤ ‖f x‖) : EndSmall p g := by
  apply small_iff.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_ (small_iff.mp h)
  exact he.mono fun x hx => mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (norm_nonneg _) _)

theorem EndSmall.prod (h : EndSmall p f) (k : EndSmall p g) :
    EndSmall p (fun x => (f x,g x)) := by
  unfold EndSmall at *
  exact h.prodMk_nhds k

theorem EndSmall.lower (h : EndSmall p f) (hq : q < p) : EndSmall q f := by
  exact small_iff.mpr (rescale_down (x:=id) (f:=fun x => ‖f x‖) hq tendsto_id (small_iff.mp h))

theorem EndSmall.zero (h : EndSmall p f) (hp : 0 < p) :
    Tendsto f (cocompact SpatialPoint) (𝓝 0) := by
  have h' := h.lower hp
  simpa only [EndSmall,Real.rpow_zero,one_smul] using h'

theorem EndSmall.clm_apply {u : SpatialPoint → E →L[ℝ] F}
    (h : EndSmall p u) (k : EndSmall q f) :
    EndSmall (p+q) (fun x => u x (f x)) := by
  have hc : Continuous (fun t : (E →L[ℝ] F) × E => t.1 t.2) :=
    continuous_fst.clm_apply continuous_snd
  unfold EndSmall at *
  have a := (hc.tendsto _).comp (h.prodMk_nhds k)
  change Tendsto _ _ (𝓝 ((0:E →L[ℝ] F) 0)) at a
  rw [zero_apply] at a
  refine a.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,smul_apply,map_smul,smul_smul,Real.rpow_add hx,mul_comm]

end JSPPenrose.FixedProfileJet.Exterior
