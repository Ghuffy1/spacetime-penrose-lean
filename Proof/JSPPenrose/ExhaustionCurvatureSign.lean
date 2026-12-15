import JSPPenrose.ExhaustionCurvatureBound

/-! Only the compact tensor support needs an estimate of the capillarity cost. A uniform cut estimate there passes to the local limit. -/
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

open Deformation

omit [T2Space M] in
theorem vanishing_trace (p : M) (h : data.secondFundamentalForm p = 0) :
    data.intrinsicTrace data.secondFundamentalForm p = 0 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  rw [data.intrinsicTrace_eq_sum data.secondFundamentalForm p
    (stdOrthonormalBasis ℝ (SpatialTangent p))]
  simp [h]

variable {P}

theorem LocalLimit.cost_limit (G : P.LocalLimit) (p : M) :
    Tendsto (fun i => |P.τ * (G.u i).F p * data.intrinsicTrace data.secondFundamentalForm p|)
      atTop (𝓝 (G.traceCost p)) :=
  ((tendsto_const_nhds.mul (G.at_point p).1).mul_const _).abs

theorem LocalLimit.curvature_control (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hρ : ∀ p, P.ρ p ≤ constraintMargin data p / 4)
    (hc : ∀ p, data.secondFundamentalForm p ≠ 0 → G.traceCost p ≤ constraintMargin data p / 4)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    let p := c.chart.symm x
    constraintMargin data p ≤
      Real.exp (4 * P.height G.F G.Z p) * coordinateScalarCurvature (P.physical c G.F G.Z) x := by
  intro p
  have cost : G.traceCost p ≤ constraintMargin data p / 4 := by
    by_cases hk : data.secondFundamentalForm p = 0
    · rw [traceCost,vanishing_trace p hk,mul_zero,abs_zero]
      exact (P.weights.2.2.2 p).1.le.trans (hρ p)
    exact hc p hk
  linarith only [G.curvature_lower hp c hx,hρ p,cost]

theorem LocalLimit.curvature_from_cuts (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hρ : ∀ p, P.ρ p ≤ constraintMargin data p / 4)
    (hc : ∀ p, data.secondFundamentalForm p ≠ 0 → ∀ᶠ i in atTop,
      |P.τ * (G.u i).F p * data.intrinsicTrace data.secondFundamentalForm p| ≤ constraintMargin data p / 4)
    (c : SmoothCoordinateChart M) {x : SpatialPoint} (hx : x ∈ c.chart.target) :
    0 < coordinateScalarCurvature (P.physical c G.F G.Z) x := by
  have bound := G.curvature_control hp hρ (fun p hk => le_of_tendsto (G.cost_limit p) (hc p hk)) c hx
  have m := (P.weights.2.2.2 (c.chart.symm x)).1.trans_le (hρ _)
  exact pos_of_mul_pos_right ((by linarith only [m] : 0 < constraintMargin data (c.chart.symm x)).trans_le
    bound) (Real.exp_pos _).le

theorem LocalLimit.curvature_off_support (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (hρ : ∀ p, P.ρ p ≤ constraintMargin data p) :
    ∃ K : Set M, IsCompact K ∧ ∀ c : SmoothCoordinateChart M, ∀ x ∈ c.chart.target,
      c.chart.symm x ∉ K → 0 ≤ coordinateScalarCurvature (P.physical c G.F G.Z) x := by
  obtain ⟨K,compact,support⟩ := P.geom.tensor_support
  refine ⟨K,compact,?_⟩
  intro c x hx h
  apply G.curvature_nonneg hp c hx
  rw [traceCost,vanishing_trace _ (support _ h),mul_zero,abs_zero,zero_add]
  exact hρ _

end JSPPenrose.FixedProfileJet.ExhaustionData
