import JSPPenrose.ScalarInteriorContinuity

/-! The local square error controls every component of the covariant Hessian when the gradients converge. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance HessianPointLimitMeas : MeasurableSpace M := borel M
local instance HessianPointLimitBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open CompactFlatHessian
variable [ConnectedSpace M]

theorem hessian_error_nonneg (e : SmoothCoordinateChart M) (i j : ℝ × A.Input) (x : SpatialPoint) :
    0 ≤ A.hessianError e i j x :=
  by
    unfold hessianError weakHessianSquare
    positivity

theorem component_error_le (e : SmoothCoordinateChart M) (i j : ℝ × A.Input) (x : SpatialPoint)
    (k l : SpatialIndex) :
    (classicalSecond (A.chartScalar e j) k l x - classicalSecond (A.chartScalar e i) k l x)^2 ≤
      A.hessianError e i j x := by
  unfold hessianError weakHessianSquare
  exact (Finset.single_le_sum (f := fun b => (classicalSecond (A.chartScalar e j) k b x -
    classicalSecond (A.chartScalar e i) k b x)^2) (fun b _ => sq_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun a : SpatialIndex => ∑ b : SpatialIndex,
        (classicalSecond (A.chartScalar e j) a b x - classicalSecond (A.chartScalar e i) a b x)^2)
        (fun _ _ => by positivity) (Finset.mem_univ k))

omit [ConnectedSpace M] in
theorem continuous_jet_at_fixed_point (e : SmoothCoordinateChart M) {x : SpatialPoint}
    (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut)
    (f : ℝ × A.Input → A.Field) (h : Continuous f) :
    Continuous (fun i => A.chartFieldJet e (f i) x) := by
  have joint := A.cut_jet_continuous e isCompact_singleton (singleton_subset_iff.mpr ht)
    (by simpa using hi) f h
  exact joint.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨mem_univ _,mem_singleton _⟩)

theorem coordinate_hessian_tendsto (e : SmoothCoordinateChart M) {x : SpatialPoint}
    (ht : x ∈ e.chart.target) (hi : e.chart.symm x ∈ interior A.cut)
    {i : ℝ × A.Input} {s : ℕ → ℝ × A.Input} (hs : Tendsto s atTop (𝓝 i))
    (hd : Tendsto (fun n => A.hessianError e i (s n) x) atTop (𝓝 0)) :
    Tendsto (fun n => coordinateHessian (e.metricInCoordinates data) (A.chartScalar e (s n)) x)
      atTop (𝓝 (coordinateHessian (e.metricInCoordinates data) (A.chartScalar e i) x)) := by
  have cont := A.continuous_jet_at_fixed_point e ht hi _ A.continuous_scalar
  have hg (k : SpatialIndex) : Tendsto (fun n => partialDerivative k (A.chartScalar e (s n)) x)
      atTop (𝓝 (partialDerivative k (A.chartScalar e i) x)) := by
    have t : Continuous (fun j => _root_.gradient (A.chartScalar e j) x k) :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp cont.snd
    simp_rw [gradient_coordinate_apply] at t
    exact (t.tendsto _).comp hs
  apply tendsto_pi_nhds.mpr
  intro k
  apply tendsto_pi_nhds.mpr
  intro l
  have q : Tendsto (fun n => classicalSecond (A.chartScalar e (s n)) l k x)
      atTop (𝓝 (classicalSecond (A.chartScalar e i) l k x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh := hd.sqrt
    rw [Real.sqrt_zero] at hh
    apply squeeze_zero (fun _ => dist_nonneg) _ hh
    intro n
    rw [Real.dist_eq]
    exact Real.abs_le_sqrt (A.component_error_le e i (s n) x l k)
  change Tendsto (fun n => classicalSecond (A.chartScalar e (s n)) l k x -
      ∑ a, coordinateChristoffel (e.metricInCoordinates data) x a k l *
        partialDerivative a (A.chartScalar e (s n)) x) atTop
    (𝓝 (classicalSecond (A.chartScalar e i) l k x -
      ∑ a, coordinateChristoffel (e.metricInCoordinates data) x a k l *
        partialDerivative a (A.chartScalar e i) x))
  exact q.sub (tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (hg a))

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
