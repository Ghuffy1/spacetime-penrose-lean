import JSPPenrose.ExhaustionHeightC2
import JSPPenrose.WarpedGraphRegularity

/-! The graph metric and its physical conformal rescaling. The strict height margin gives a uniform lower comparison. -/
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


open WarpedGraph

def graph (c : SmoothCoordinateChart M) (F Z : M → ℝ) : TensorField :=
  metric (c.metricInCoordinates data) (P.lapse c F Z) (F ∘ c.chart.symm)

def physical (c : SmoothCoordinateChart M) (F Z : M → ℝ) : TensorField :=
  fun y => Real.exp (4 * P.hChart c F Z y) • P.graph c F Z y

omit [T2Space M] in
theorem graph_pos (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    (P.graph c F Z y).PosDef :=
  metric_posDef _ _ _ (c.metricInCoordinates_posDef data hy)

omit [T2Space M] in
theorem physical_pos (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    (P.physical c F Z y).PosDef :=
  (P.graph_pos c F Z hy).smul (Real.exp_pos _)

omit [T2Space M] in
theorem physical_dominates (c : SmoothCoordinateChart M) (F Z : M → ℝ)
    {y : SpatialPoint} (hy : y ∈ c.chart.target) (h : -P.ε < P.height F Z (c.chart.symm y)) :
    (P.physical c F Z y - Real.exp (-4*P.ε) • c.metricInCoordinates data y).PosDef := by
  let g := c.metricInCoordinates data y
  let a := Real.exp (4 * P.hChart c F Z y)
  have lt : 0 < a - Real.exp (-4*P.ε) := by
    apply sub_pos.mpr
    apply Real.exp_lt_exp.mpr
    change -4 * P.ε < 4 * P.height F Z (c.chart.symm y)
    linarith
  have r : (P.graph c F Z y - g).PosSemidef := by
    unfold graph metric
    dsimp only [g]
    rw [add_sub_cancel_left]
    apply Matrix.PosSemidef.smul _ (sq_nonneg _)
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star
      (fun i => partialDerivative i (F ∘ c.chart.symm) y)
  have p := ((c.metricInCoordinates_posDef data hy).smul lt).add_posSemidef
    (r.smul (show 0 ≤ a from (Real.exp_pos _).le))
  rw [sub_smul,smul_sub] at p
  change (a • P.graph c F Z y - Real.exp (-4*P.ε) • g).PosDef
  convert p using 1
  unfold g
  abel

variable {P}

theorem LocalLimit.graph_C2 (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ 2 (P.graph c G.F G.Z) y :=
  metric_contDiffAt_order 2 _ _ _ ((c.metricInCoordinates_contDiffAt data hy).of_le (by simp))
    (G.lapse_C2 hp c hy) (G.C3_chart hp c hy)

theorem LocalLimit.physical_C2 (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (c : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ 2 (P.physical c G.F G.Z) y :=
  (contDiffAt_const.mul (G.height_C2 hp c hy)).exp.smul (G.graph_C2 hp c hy)

end JSPPenrose.FixedProfileJet.ExhaustionData
