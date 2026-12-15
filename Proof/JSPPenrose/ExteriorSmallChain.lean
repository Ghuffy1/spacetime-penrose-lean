import JSPPenrose.ExteriorSmall

/-! Quantitative first-order chain rule when the outer function has zero differential at the limiting state. -/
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

theorem EndSmall.smooth {a : E} {T : E → F} (h : EndSmall p (fun x => f x - a))
    (hf : Tendsto f (cocompact SpatialPoint) (𝓝 a)) (ht : ContDiffAt ℝ 1 T a) :
    EndSmall p (fun x => T (f x) - T a) := by
  obtain ⟨K,s,hs,hK⟩ := ht.exists_lipschitzOnWith
  have lim := (small_iff.mp h).const_mul (K:ℝ)
  rw [mul_zero] at lim
  apply small_iff.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_ lim
  filter_upwards [hf.eventually (eventually_mem_set.mpr hs)] with x hx
  have b := hK.dist_le_mul (f x) hx a (mem_of_mem_nhds hs)
  rw [dist_eq_norm,dist_eq_norm] at b
  rw [mul_left_comm (K:ℝ)]
  exact mul_le_mul_of_nonneg_left b (Real.rpow_nonneg (norm_nonneg _) _)

theorem EndSmall.smooth_zero {a : E} {T : E → F} (h : EndSmall p (fun x => f x - a))
    (hf : Tendsto f (cocompact SpatialPoint) (𝓝 a)) (ht : ContDiffAt ℝ 1 T a) (hz : T a = 0) :
    EndSmall p (fun x => T (f x)) := by
  simpa only [hz,sub_zero] using h.smooth hf ht

theorem small_chain {a : E} {T : E → ℝ}
    (hf : Tendsto f (cocompact SpatialPoint) (𝓝 a))
    (hs : EndSmall p (fun x => f x - a))
    (hd : ∀ᶠ x in cocompact SpatialPoint, DifferentiableAt ℝ f x)
    {i : SpatialIndex} (h : EndSmall q (fun x => fderiv ℝ f x (spatialDirection i)))
    (ht : ContDiffAt ℝ 2 T a) (hzero : fderiv ℝ T a = 0) :
    EndSmall (p+q) (partialD i (T ∘ f)) := by
  have h' := hs.smooth_zero hf (ht.fderiv_right (m:=1) (by norm_num)) hzero
  apply (h'.clm_apply h).congr
  filter_upwards [hd,hf.eventually (ht.eventually (by norm_num))] with x hx htx
  unfold partialD
  rw [fderiv_comp _ (htx.differentiableAt (by norm_num)) hx]
  rfl

theorem EndSmall.component {v : SpatialPoint → CartesianPoint}
    (h : EndSmall p v) (i : SpatialIndex) : EndSmall p (fun x => v x i) :=
  h.mono (Eventually.of_forall fun x => norm_le_pi_norm (v x) i)

theorem EndSmall.row {v : TensorField}
    (h : EndSmall p v) (i : SpatialIndex) : EndSmall p (fun x => v x i) := by
  exact h.mono (Eventually.of_forall fun x =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg (v x))).mpr fun _ => Matrix.norm_apply_le_norm _)

end JSPPenrose.FixedProfileJet.Exterior
