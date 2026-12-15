import JSPPenrose.SourceChartLimit
import JSPPenrose.ResponseIntegral

/-! Strong convergence of the physical bulk load on compact subsets of the cut interior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance SourceInteriorLimitMeas : MeasurableSpace M := borel M
local instance SourceInteriorLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

variable [ConnectedSpace M]

def physicalError (i j : ℝ × A.Input) (x : M) :=
  |A.responseSource j.1 j.2 x - A.responseSource i.1 i.2 x|

theorem physical_error_integrable (i j : ℝ × A.Input) :
    IntegrableOn (A.physicalError i j) (interior A.cut) data.volume :=
  ((A.response_source_integrable j.1 j.2).sub (A.response_source_integrable i.1 i.2)).abs

theorem source_local_limit {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input}
    (hs : Tendsto s atTop (𝓝 i)) (B : ℝ) (hb : 0 ≤ B)
    (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    (p : M) (hp' : p ∈ interior A.cut) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ W ⊆ interior A.cut ∧
      Tendsto (fun n => ∫ x in W, A.physicalError i (s n) x ∂data.volume) atTop (𝓝 0) := by
  obtain ⟨e,src,he,r,hr,ht,hi,hess⟩ := A.scalar_hessian_continuity i p hp'
  let D := ball (0 : SpatialPoint) r
  have target : D ⊆ e.chart.target := ball_subset_closedBall.trans ht
  have hit : p ∈ e.chart.symm '' D := ⟨e.chart p,he.symm ▸ mem_ball_self hr,e.chart.left_inv src⟩
  refine ⟨e.chart.symm '' D,e.chart.isOpen_image_symm_of_subset_target isOpen_ball target,hit,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hi x (ball_subset_closedBall hx)
  apply (A.source_error_integral e r ht hi hs B hb hp hbi time bd hess).congr'
  apply Eventually.of_forall
  intro n
  have hc : ContinuousOn (A.physicalError i (s n) ∘ e.chart.symm) D :=
    ((A.response_source_continuous (s n).1 (s n).2).sub (A.response_source_continuous i.1 i.2)).abs.comp
      (e.chart.continuousOn_symm.mono target) (fun x hx => hi x (ball_subset_closedBall hx))
  dsimp only
  rw [response_chart_integral e data (fun y _ => A.geom.interior y) D isOpen_ball target _ hc]
  apply setIntegral_congr_fun isOpen_ball.measurableSet
  intro x _
  simp only [sourceError,physicalError,SmoothCoordinateChart.weightedSource,
    ← mul_sub,abs_mul,abs_of_nonneg (e.volumeDensity_nonneg data x)]

theorem source_interior_limit {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input}
    (hs : Tendsto s atTop (𝓝 i)) (B : ℝ) (hb : 0 ≤ B)
    (hp : i.1 ∈ Icc (0:ℝ) 4) (hbi : ‖i.2‖ ≤ B)
    (time : ∀ n, (s n).1 ∈ Icc (0:ℝ) 4) (bd : ∀ n, ‖(s n).2‖ ≤ B)
    {K : Set M} (hc : IsCompact K) (hi : K ⊆ interior A.cut) :
    Tendsto (fun n => ∫ x in K, A.physicalError i (s n) x ∂data.volume) atTop (𝓝 0) := by
  classical
  choose W op hit sub lim using (fun p : K =>
    A.source_local_limit hs B hb hp hbi time bd p (hi p.property))
  obtain ⟨t,cover⟩ := hc.elim_finite_subcover W op (by
    intro p h
    exact mem_iUnion.mpr ⟨⟨p,h⟩,hit ⟨p,h⟩⟩)
  have limit : Tendsto (fun n => ∑ p ∈ t, ∫ x in W p, A.physicalError i (s n) x ∂data.volume)
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum t (fun p _ => lim p)
  apply squeeze_zero (fun _ => integral_nonneg fun x => abs_nonneg _) _ limit
  intro n
  let S := A.physicalError i (s n)
  let F (p : K) := (W p).indicator S
  have integrable (p : K) : Integrable (F p) data.volume :=
    (integrable_indicator_iff (op p).measurableSet).mpr
      ((A.physical_error_integrable i (s n)).mono_set (sub p))
  have nn (p : K) (x : M) : 0 ≤ F p x :=
    indicator_nonneg (fun y _ => abs_nonneg _) x
  calc
    _ ≤ ∫ x in K, ∑ p ∈ t, F p x ∂data.volume := by
      apply setIntegral_mono_on ((A.physical_error_integrable i (s n)).mono_set hi)
        (integrable_finsetSum _ fun p _ => (integrable p).integrableOn) hc.measurableSet
      intro x hx
      obtain ⟨p,hp'⟩ := mem_iUnion.mp (cover hx)
      obtain ⟨pt,hw⟩ := mem_iUnion.mp hp'
      exact (indicator_of_mem hw S).symm.le.trans (Finset.single_le_sum (f := fun p => F p x)
        (fun p _ => nn p x) pt)
    _ ≤ ∫ x, ∑ p ∈ t, F p x ∂data.volume :=
      setIntegral_le_integral (integrable_finsetSum _ fun p _ => integrable p)
        (Eventually.of_forall fun x => Finset.sum_nonneg fun p _ => nn p x)
    _ = _ := by
      rw [integral_finsetSum _ fun p _ => integrable p]
      exact Finset.sum_congr rfl fun p _ => integral_indicator (op p).measurableSet

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
