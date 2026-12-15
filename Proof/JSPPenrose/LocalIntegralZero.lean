import JSPPenrose.ResponseChartSource

/-! A jointly continuous integrand that vanishes at a parameter has vanishing integral on a fixed chart ball. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.CompactFlatHessian
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

variable {I : Type*} [TopologicalSpace I] [FirstCountableTopology I]

theorem integral_vanishes_on_ball (i : I) (p : SpatialPoint) (R : ℝ)
    (f : I → SpatialPoint → ℝ)
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ closedBall p R))
    (hz : ∀ x ∈ closedBall p R, f i x = 0) :
    Tendsto (fun j => ∫ x in ball p R, f j x) (𝓝 i) (𝓝 0) := by
  have sec (j : I) : ContinuousOn (f j) (closedBall p R) := by
    exact hc.comp (f := fun x => (j,x)) (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨mem_univ _,hx⟩)
  obtain ⟨s,hs,hu⟩ := (isCompact_closedBall p R).mem_uniformity_of_prod
    (f := f) hc (mem_univ i) (Metric.dist_mem_uniformity zero_lt_one)
  rw [nhdsWithin_univ] at hs
  have h : Tendsto (fun j => ∫ x in ball p R, f j x) (𝓝 i)
      (𝓝 (∫ _ in ball p R, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun j =>
        ((sec j).mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet
    · filter_upwards [hs] with j hj
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have b : dist (f j x) (f i x) < 1 := hu j hj x (ball_subset_closedBall hx)
      rw [hz x (ball_subset_closedBall hx),dist_zero_right] at b
      exact b.le
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hh : ContinuousOn (fun j => f j x) univ :=
        hc.comp (f := fun j => (j,x)) (continuous_id.prodMk continuous_const).continuousOn
          (fun j hj => ⟨hj,ball_subset_closedBall hx⟩)
      simpa only [hz x (ball_subset_closedBall hx)] using (continuousOn_univ.mp hh).tendsto i
  simpa only [integral_zero] using h

end JSPPenrose.CompactFlatHessian
