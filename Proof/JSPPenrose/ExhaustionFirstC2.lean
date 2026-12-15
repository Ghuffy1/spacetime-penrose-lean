import JSPPenrose.ExhaustionGraphBalance
import JSPPenrose.ExhaustionFirstBalance

/-! Interior twice continuous differentiability of the limiting scalar from the local weak trace. -/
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


variable {P}

theorem LocalLimit.local_first_C2 (G : P.LocalLimit) (c : SmoothCoordinateChart M)
    {R : ℝ} (hR : 0 < R) (ht : closedBall (0:SpatialPoint) R ⊆ c.chart.target)
    (hf : JetConvergence (fun n => (G.u n).F ∘ c.chart.symm) (G.F ∘ c.chart.symm) R)
    (hz : JetConvergence (fun n => (G.u n).Z ∘ c.chart.symm) (G.Z ∘ c.chart.symm) R) :
    ∃ r > (0:ℝ), r < R ∧ ContDiffOn ℝ 2 (G.F ∘ c.chart.symm) (ball 0 r) := by
  let f := G.F ∘ c.chart.symm
  let w := G.Z ∘ c.chart.symm
  let a := R/2
  let K := closedBall (0:SpatialPoint) a
  let U := ball (0:SpatialPoint) a
  have ha : 0 < a := half_pos hR
  have hlt : a < R := half_lt_self hR
  have sub : K ⊆ ball 0 R := closedBall_subset_ball hlt
  have hit : K ⊆ c.chart.target := (sub.trans ball_subset_closedBall).trans ht
  have cf (x) (hx : x ∈ K) : ContDiffAt ℝ 1 f x := hf.regular.contDiffAt (isOpen_ball.mem_nhds (sub hx))
  have cw (x) (hx : x ∈ K) : ContDiffAt ℝ 1 w x := hz.regular.contDiffAt (isOpen_ball.mem_nhds (sub hx))
  obtain ⟨v,hv,val,der⟩ := graph_of_C1_on_ball cf
  have test := P.graph_balance c hit cf cw (G.first_balance c hlt ht hf hz) v val der
  obtain ⟨H,α,hα,hold⟩ := hz.holder hlt
  have compact : IsCompact K := isCompact_closedBall _ _
  have grad : ContinuousOn (_root_.gradient f) K :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (fun y hy => ((cf y hy).continuousAt_fderiv one_ne_zero).continuousWithinAt)
  obtain ⟨V,values⟩ := compact.exists_bound_of_continuousOn (hf.regular.continuousOn.mono sub)
  obtain ⟨B,slopes⟩ := compact.exists_bound_of_continuousOn grad
  have ne : (0:SpatialPoint) ∈ K := mem_closedBall_self ha.le
  have hval : ∀ᵐ y ∂volume.restrict U, |v 0 y| ≤ V := by
    filter_upwards [val,ae_restrict_mem isOpen_ball.measurableSet] with y hy hy'
    rw [hy,← Real.norm_eq_abs]
    exact values y (ball_subset_closedBall hy')
  have hslope : ∀ᵐ y ∂volume.restrict U, ‖vectorOfClasses (fun i => v i.succ) y‖ ≤ B := by
    filter_upwards [der,ae_restrict_mem isOpen_ball.measurableSet] with y hy hy'
    rw [hy]
    exact slopes y (ball_subset_closedBall hy')
  obtain ⟨g,r,hr,hra,reg,matchv,_⟩ :=
    exists_local_C1_holder_zero_profile_C2_of_coordinate_weak_equation 0 a ha
      (ball 0 R) isOpen_ball sub (c.metricInCoordinates data) (c.tensorInCoordinates data) w
      (fun y hy => c.metricInCoordinates_contDiffAt data (ht (ball_subset_closedBall hy)))
      (fun y hy => c.tensorInCoordinates_contDiffAt data (ht (ball_subset_closedBall hy)))
      (fun y hy => hz.regular.contDiffAt (isOpen_ball.mem_nhds hy)) H α hα hold
      (fun y hy => c.metricInCoordinates_posDef data (ht (ball_subset_closedBall hy)))
      P.n P.positive P.τ B ((norm_nonneg _).trans (slopes _ ne)) v hv V
      ((norm_nonneg _).trans (values _ ne)) hval hslope test
  have rel : ball (0:SpatialPoint) r ⊆ U := ball_subset_ball hra.le
  have same : EqOn f g (ball 0 r) := Measure.eqOn_open_of_ae_eq
    (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset rel val.symm) matchv.symm)
    isOpen_ball (hf.regular.continuousOn.mono (ball_subset_ball (hra.trans hlt).le)) reg.continuousOn
  exact ⟨r,hr,hra.trans hlt,reg.congr same⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
