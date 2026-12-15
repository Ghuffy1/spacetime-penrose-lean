import JSPPenrose.ExhaustionHessianError

/-! Uniform quadratic growth and strong Hessian convergence imply convergence in the integral of the absolute difference. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open TopologicalSpace EllipticPdes CoupledWarp


open CompactFlatHessian

theorem integral_of_quadratic_growth {r : ℝ} {f u : ℕ → SpatialPoint → ℝ} {g v : SpatialPoint → ℝ}
    {W : ℝ} (hw : 0 < W)
    (reg : ∀ x ∈ closedBall (0:SpatialPoint) r, ContDiffAt ℝ 2 g x)
    (cont : ContinuousOn v (closedBall (0:SpatialPoint) r))
    (bd : ∀ᶠ i in atTop, ContinuousOn (u i) (closedBall (0:SpatialPoint) r) ∧
      ∀ x ∈ closedBall (0:SpatialPoint) r, ContDiffAt ℝ 2 (f i) x ∧
      |u i x| ≤ W * (1 + weakHessianSquare (classicalSecond (f i)) x))
    (h : Tendsto (fun i => ∫ x in ball (0:SpatialPoint) r, error (f i) g x) atTop (𝓝 0))
    (point : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ∀ x ∈ ball (0:SpatialPoint) r,
      Tendsto (fun n => error (f (s n)) g x) atTop (𝓝 0) →
      Tendsto (fun n => u (s n) x) atTop (𝓝 (v x))) :
    Tendsto (fun i => ∫ x in ball (0:SpatialPoint) r, |u i x - v x|) atTop (𝓝 0) := by
  let K := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  have hc : IsCompact K := isCompact_closedBall _ _
  have energy : ContinuousOn (weakHessianSquare (classicalSecond g)) K := by
    unfold weakHessianSquare
    apply continuousOn_finsetSum
    intro k _
    apply continuousOn_finsetSum
    intro l _ x hx
    exact ((classical_second_continuous (reg x hx) k l).pow 2).continuousWithinAt
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn energy
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn cont
  obtain ⟨N,hN⟩ := eventually_atTop.mp bd
  have tail (i : ℕ) := hN (i+N) (Nat.le_add_left N i)
  have int (w : SpatialPoint → ℝ) (cw : ContinuousOn w K) : Integrable w (volume.restrict U) :=
    (cw.integrableOn_compact hc).mono_set ball_subset_closedBall
  apply (tendsto_add_atTop_iff_nat N).mp
  refine integral_zero_with_remainder (fun i x => |u (i+N) x - v x|)
    (fun i => error (f (i+N)) g) (W * (1+2*|A|) + |B|) (2*W) (by positivity) (by positivity)
    (fun i => int _ (((tail i).1.sub cont).abs))
    (fun i => int _ (error_continuous (fun x hx => ((tail i).2 x hx).1) reg))
    ?_ ((tendsto_add_atTop_iff_nat N).mpr h) ?_
  · intro i
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hx' := ball_subset_closedBall hx
    have a : weakHessianSquare (classicalSecond g) x ≤ |A| :=
      (le_abs_self _).trans ((hA x hx').trans (le_abs_self _))
    have b : |v x| ≤ |B| := (hB x hx').trans (le_abs_self _)
    refine ⟨abs_nonneg _,error_nonneg _ _ _,?_⟩
    apply le_trans ((abs_sub _ _).trans (add_le_add ((tail i).2 x hx').2 b))
    nlinarith only [mul_le_mul_of_nonneg_left a hw.le,
      mul_le_mul_of_nonneg_left (energy_control (f (i+N)) g x) hw.le]
  intro s hs
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
  intro err
  have t := point _ ((tendsto_add_atTop_nat N).comp hs) x hx err
  simpa only [Function.comp_apply,sub_self,abs_zero] using (t.sub_const (v x)).abs

end JSPPenrose.FixedProfileJet.ExhaustionData
