import JSPPenrose.ExteriorSlowRadius

/-! An axial third derivative estimate in a normed target. -/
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

theorem first_axis_bound (u : SpatialPoint → E) (i : SpatialIndex) (x : SpatialPoint) :
    ‖fderiv ℝ u x (spatialDirection i)‖ ≤ ‖iteratedFDeriv ℝ 1 u x‖ := by
  rw [norm_iteratedFDeriv_one]
  exact (fderiv ℝ u x).unit_le_opNorm _ (unit_direction i).le

theorem third_axis_bound (f : SpatialPoint → E) (a : E) (i : SpatialIndex) (x : SpatialPoint) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (spatialDirection i)‖ ≤
      ‖iteratedFDeriv ℝ (1+1+1) (fun y => f y - a) x‖ := by
  have eq : fderiv ℝ (fun y => f y-a) = fderiv ℝ f := funext fun _ => fderiv_sub_const _
  rw [← norm_iteratedFDeriv_fderiv,
    ← norm_iteratedFDeriv_fderiv,eq]
  exact first_axis_bound (fderiv ℝ (fderiv ℝ f)) i x

theorem third_axis_small (f : SpatialPoint → E) (a : E) (i : SpatialIndex)
    {C R : ℝ} (h : ∀ x : SpatialPoint, R < ‖x‖ →
      ‖iteratedFDeriv ℝ 3 (fun y => f y-a) x‖ ≤ C * ‖x‖ ^ (-q)) (hp : p < q) :
    EndSmall p (fun x => fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x (spatialDirection i)) := by
  apply small_of_bound (C:=C) hp
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  exact (third_axis_bound f a i x).trans (h x hx)

end JSPPenrose.FixedProfileJet.Exterior
