import JSPPenrose.ResponseChartSource

/-! Control of the total variation of the local weighted source, with a common radius and growth constant. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance ResponseMorreyMeas : MeasurableSpace M := borel M
local instance ResponseMorreyBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable [ConnectedSpace M]

structure LocalMassControl (g : SpatialPoint → ℝ) (R W : ℝ) : Prop where
  measurable : Measurable g
  integrable : Integrable g volume
  growth : ∀ c : SpatialPoint, ∀ r : ℝ, 0 < r → r ≤ R →
    (volume.withDensity (fun x => ENNReal.ofReal |g x|)) (closedBall c r) ≤
      ENNReal.ofReal (W * r^(1+(3/2:ℝ)))

theorem ChartMassBound.localize {base : SpatialPoint} {a L W : ℝ} {U : Set SpatialPoint}
    {f g : SpatialPoint → ℝ} (bound : ChartMassBound f base U a L)
    (ha : 0 < a) (ha1 : a ≤ 1) (hw : 0 ≤ W) (hu : IsOpen U)
    (hg : ContinuousOn g (ball base (a/4) ∩ U))
    (small : ∀ x ∈ ball base (a/4) ∩ U, |g x| ≤ W * (1 + weakHessianSquare (classicalSecond f) x)) :
    LocalMassControl ((ball base (a/4) ∩ U).indicator g) (a/4) (growthConstant W L) := by
  classical
  have meas : Measurable ((ball base (a/4) ∩ U).indicator g) := by
    rw [← Set.piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise hg continuous_zero.continuousOn
      (isOpen_ball.inter hu).measurableSet
  have h := bound.density ha ha1 hw hu meas (fun x hx => by
    rw [indicator_of_mem hx]; exact small x hx) (fun _ hx => indicator_of_notMem hx _)
  exact ⟨meas,h.1,h.2⟩

theorem response_source_morrey (B : ℝ) (hb : 0 ≤ B)
    (e : SmoothCoordinateChart M) {p : SpatialPoint} {U : Set SpatialPoint} (hu : IsOpen U)
    {a L : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 < L)
    (ht : closedBall p (2*a) ⊆ e.chart.target)
    (hi : ∀ x ∈ closedBall p (2*a), x ∈ U → e.chart.symm x ∈ interior A.cut)
    (mass : ∀ i : A.BoundedInput B, ChartMassBound (A.scalarFamily B i ∘ e.chart.symm) p U a L) :
    ∃ C > (0:ℝ), ∀ s ∈ Icc (0:ℝ) 4, ∀ Z : A.Input, ‖Z‖ ≤ B →
      LocalMassControl ((ball p (a/4) ∩ U).indicator (e.weightedSource data (A.responseSource s Z)))
        (a/4) C := by
  obtain ⟨W,hW,bd⟩ := A.response_chart_source_bound B hb e (isCompact_closedBall _ _) ht
  have sub : ball p (a/4) ∩ U ⊆ closedBall p (2*a) :=
    inter_subset_left.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  refine ⟨growthConstant W L,by unfold growthConstant; positivity,?_⟩
  intro s hs Z hZ
  apply (mass ⟨(s,Z),hZ⟩).localize ha ha1 hW.le hu
  · exact ((e.volumeDensity_continuousOn data).mono (sub.trans ht)).mul
      ((A.response_source_continuous s Z).comp (e.chart.continuousOn_symm.mono (sub.trans ht))
        (fun x hx => hi x (sub hx) hx.2))
  exact fun x hx => bd s hs Z hZ x (sub hx) (hi x (sub hx) hx.2)

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
