import JSPPenrose.HessianErrorGrowth
import JSPPenrose.ResponsePointLimit
import JSPPenrose.VanishingRemainder

/-! Local L¹ convergence of the complete scalar source of the frozen variational equation, including its quadratic Hessian terms. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance SourceChartLimitMeas : MeasurableSpace M := borel M
local instance SourceChartLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable [ConnectedSpace M]

theorem source_error_continuous (e : SmoothCoordinateChart M) (i j : ℝ × A.Input)
    {D : Set SpatialPoint} (ht : D ⊆ e.chart.target)
    (hi : ∀ x ∈ D, e.chart.symm x ∈ interior A.cut) :
    ContinuousOn (A.sourceError e i j) D := by
  have h (k : ℝ × A.Input) : ContinuousOn (e.weightedSource data (A.responseSource k.1 k.2)) D :=
    ((e.volumeDensity_continuousOn data).mono ht).mul
      ((A.response_source_continuous k.1 k.2).comp (e.chart.continuousOn_symm.mono ht) hi)
  exact ((h j).sub (h i)).abs

theorem source_error_tendsto (e : SmoothCoordinateChart M) {x : SpatialPoint}
    (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut)
    {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input} (hs : Tendsto s atTop (𝓝 i))
    (hd : Tendsto (fun n => A.hessianError e i (s n) x) atTop (𝓝 0)) :
    Tendsto (fun n => A.sourceError e i (s n) x) atTop (𝓝 0) := by
  have h := (A.scalar_source_tendsto e ht hi hs hd).const_mul (e.volumeDensity data x)
  have diff := (h.sub_const (e.volumeDensity data x * A.responseSource i.1 i.2 (e.chart.symm x))).abs
  simpa only [sourceError,SmoothCoordinateChart.weightedSource,sub_self,abs_zero] using! diff

theorem source_error_integral (e : SmoothCoordinateChart M) (r : ℝ)
    (ht : closedBall (0 : SpatialPoint) r ⊆ e.chart.target)
    (hi : ∀ x ∈ closedBall (0 : SpatialPoint) r, e.chart.symm x ∈ interior A.cut)
    {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input} (hs : Tendsto s atTop (𝓝 i))
    (B : ℝ) (hb : 0 ≤ B) (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    (he : Tendsto (fun j => ∫ x in ball (0:SpatialPoint) r, A.hessianError e i j x) (𝓝 i) (𝓝 0)) :
    Tendsto (fun n => ∫ x in ball (0:SpatialPoint) r, A.sourceError e i (s n) x) atTop (𝓝 0) := by
  let D := closedBall (0:SpatialPoint) r
  let U := ball (0:SpatialPoint) r
  have hc : IsCompact D := isCompact_closedBall _ _
  have int (f : SpatialPoint → ℝ) (h : ContinuousOn f D) : Integrable f (volume.restrict U) :=
    (h.integrableOn_compact hc).mono_set ball_subset_closedBall
  obtain ⟨C,hc',K,hk,est⟩ := A.source_error_bound e i hc ht hi B hb hp hbi
  apply integral_zero_with_remainder (fun n => A.sourceError e i (s n))
    (fun n => A.hessianError e i (s n)) C K hc'.le hk.le
    (fun n => int _ (A.source_error_continuous e i (s n) ht hi))
    (fun n => int _ (A.hessian_error_continuous e i (s n) ht hi)) _ (he.comp hs)
  · intro t h
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    have hx' := ball_subset_closedBall hx
    exact A.source_error_tendsto e (ht hx') (hi x hx') (hs.comp h)
  · intro n
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact ⟨abs_nonneg _,A.hessian_error_nonneg e _ _ _,est _ (time n) (bd n) x (ball_subset_closedBall hx)⟩

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
