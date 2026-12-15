import JSPPenrose.FrozenSlopeMatrix
import JSPPenrose.PartialHolderDerivative
import JSPPenrose.HessianEnergyMorrey

/-! A common radius for the slopes of all bounded solutions on the chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise


variable {p : SpatialPoint} {R ell mb sp S P : ℝ}
    {u : SpatialPoint → ℝ} {J : SpatialPoint → SpatialPoint → SpatialPoint}

theorem slope_distance_bound (u : SpatialPoint → ℝ) (x y : SpatialPoint) :
    dist (gradient u x) (gradient u y) = ‖fderiv ℝ u x - fderiv ℝ u y‖ := by
  change dist ((InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ u x))
    ((InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ u y)) = _
  rw [dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map]

theorem ChartFluxEquation.slope_oscillation (hr : 0 < R) (hl : 0 < ell) (hm : ell ≤ mb)
    (hs : 0 ≤ sp) (hf : 0 ≤ S) (hg : 0 ≤ P) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ r > (0:ℝ), r ≤ R/8 ∧
      ∀ u J, ChartFluxEquation p R ell mb sp S P u J →
      ∀ c ∈ ball p (R/8), ∀ x ∈ ball c r, gradient u x ∈ ball (gradient u c) ρ := by
  obtain ⟨a,ha,C,hC,h⟩ := ChartFluxEquation.slope_holder (p := p) hr hl hm hs hf hg
  have cont : Continuous (fun t : ℝ => 3 * C * t^a) :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr ha.le)
  have eq : 3 * C * (0:ℝ)^a < ρ := by rwa [Real.zero_rpow ha.ne',mul_zero]
  have ev : ∀ᶠ t : ℝ in 𝓝 0, 3 * C * t^a < ρ :=
    cont.continuousAt.eventually (gt_mem_nhds eq)
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioo (0:ℝ) (R/8) := Ioo_mem_nhdsGT (by positivity)
  obtain ⟨r,⟨hr',hsmall⟩,close⟩ :=
    (small.and (ev.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨r,hr',hsmall.le,?_⟩
  intro u J E c hc x hx
  have hc' : c ∈ ball p (R/4) := ball_subset_ball (by linarith) hc
  have hx' : x ∈ ball p (R/4) := ball_subset_ball
    (by linarith : R/8 + r ≤ R/4) (chart_near_center hc hx)
  rw [mem_ball,slope_distance_bound]
  refine (fderiv_holder_bound_of_partialD_bound u _ a C (h u J E) c hc' x hx').trans_lt ?_
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (mem_ball.mp hx).le ha.le) (by positivity)) close

end JSPPenrose.CompactFlatHessian
