import JSPPenrose.PhysicalEntryIdentification
import JSPPenrose.ExteriorStateRate

/-! First-order decay of all coordinate state variables for each exponent below both the metric rate and one. -/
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


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {u : ℕ → P.Solution} {x : ℕ → SpatialPoint}


theorem LocalLimit.regular_end (G : P.LocalLimit)
    (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) (hrate : 1/2 < P.rate)
    {q : ℝ} (hq : 0 < q) (hq₁ : q < 1) (hq₂ : q < P.rate) :
    RegularEnd (P.endFields e G.F G.Z) P.endParameters q := by
  obtain ⟨B,_,r,_,hz⟩ := G.inverse_decay hp he hrate
  obtain ⟨A,_,d,hd,s,_,hf⟩ := G.end_gradient_decay e he
  obtain ⟨C,_,t,_,hj⟩ := G.end_jet_rate hp he hrate
  have hc : ∀ᶠ y in cocompact SpatialPoint,
      ‖hess (G.F ∘ e.chart.symm) y‖ + ‖Exterior.grad (G.Z ∘ e.chart.symm) y‖ ≤
        C * radial 2 y := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop t] with y hy
    rw [radial,Real.rpow_neg (norm_nonneg _),Real.rpow_two,← div_eq_mul_inv]
    exact hj y hy
  have hq' : q+1 < 2 := by linarith only [hq₁]
  refine Exterior.regular_end hq hq₂ ((G.end_equations hp he).mono fun _ h => h.1)
    (P.end_conditions e he).2 ?_ ?_ ?_ ?_
  · exact small_of_bound (C:=B) hq₁
      ((tendsto_norm_cocompact_atTop.eventually_gt_atTop r).mono fun y hy => hz y hy)
  · have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q d hd).comp
      (tendsto_norm_cocompact_atTop (E:=SpatialPoint))).const_mul A
    rw [mul_zero] at hlim
    apply small_iff.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ =>
      mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ?_ hlim
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop s] with y hy
    simp only [Function.comp_apply,neg_mul]
    rw [mul_left_comm A]
    exact mul_le_mul_of_nonneg_left ((grad_norm _ _).trans (hf y hy))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · exact small_of_bound (C:=C) hq'
      (hc.mono fun y hy => (le_add_of_nonneg_left (norm_nonneg _)).trans hy)
  · exact small_of_bound (C:=C) hq'
      (hc.mono fun y hy => (le_add_of_nonneg_right (norm_nonneg _)).trans hy)

end JSPPenrose.FixedProfileJet.ExhaustionData
