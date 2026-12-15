import JSPPenrose.EndHomogeneousEquation

/-! Uniform bounds for the two end metrics and vanishing of the initial tensor beyond one radius. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology

theorem end_metric_bounds (g : TensorField) {p : ℝ}
    (h : TensorDecay 2 p (fun y => g y - 1)) (hp : 0 < p) :
    ∀ᶠ y in cocompact SpatialPoint, ‖(g y)⁻¹‖ ≤ 2 ∧ ‖fderiv ℝ g y‖ ≤ 1 := by
  have h1 : Tendsto g (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using (h.tendsto_zero hp).add_const (1:CovariantTensor)
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1 : CovariantTensor).det) := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [Matrix.det_one, heq]
    exact continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num)
  have hi : Tendsto (fun y => (g y)⁻¹) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using
      (continuousAt_matrix_inv (1:CovariantTensor) hscalar).tendsto.comp h1
  have hd : Tendsto (fun y => ‖fderiv ℝ g y‖) (cocompact SpatialPoint) (𝓝 0) := by
    have H := (h.iteratedFDeriv_tendsto_zero (by decide : 1 ≤ 2) hp).norm
    simpa only [norm_iteratedFDeriv_one,norm_zero,fderiv_sub_const] using H
  have hnorm : ‖(1:CovariantTensor)‖ < 2 := by
    apply (Matrix.norm_lt_iff (by norm_num : (0:ℝ) < 2)).mpr
    intro i j
    rw [Matrix.one_apply]
    split <;> norm_num
  exact (hi.norm.eventually_lt_const hnorm).and
    (hd.eventually_lt_const one_pos) |>.mono fun _ hy => ⟨hy.1.le,hy.2.le⟩

omit [T2Space M] in
theorem end_conditions (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    (∀ᶠ y in cocompact SpatialPoint, y ∈ e.chart.target) ∧
      TensorDecay 2 P.rate (fun y => e.metricInCoordinates data y - 1) := by
  rcases he with rfl|he
  · exact ⟨(tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop P.r₁)).mono
      (fun _ h => P.geom.first_exterior h),P.geom.first_decay⟩
  obtain rfl := mem_singleton_iff.mp he
  exact ⟨(tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop P.r₂)).mono
    (fun _ h => P.geom.second_exterior h),P.geom.second_decay⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
