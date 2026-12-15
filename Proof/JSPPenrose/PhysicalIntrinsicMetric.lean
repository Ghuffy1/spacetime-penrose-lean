import JSPPenrose.PhysicalWarpedData

/-! The graph and conformal factor define a smooth intrinsic Riemannian metric with the required formula in every chart. -/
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


variable {P}


def LocalLimit.warped (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) :
    SmoothInitialData M :=
  warpedData data G.F (profileLapse P.n ∘ P.height G.F G.Z) (G.smooth hp).1
    ((profileLapse_contDiff P.n).comp_contMDiff (G.smooth_height hp))

def LocalLimit.deformed (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) :
    SmoothInitialData M :=
  (G.warped hp).conformal (Real.exp ∘ P.height G.F G.Z)
    (Real.contDiff_exp.comp_contMDiff (G.smooth_height hp)) (fun _ => Real.exp_pos _)

theorem LocalLimit.warped_coordinates (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (e : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ e.chart.target) :
    e.metricInCoordinates (G.warped hp) y = P.graph e G.F G.Z y :=
  warped_metric_chart (profileLapse P.n ∘ P.height G.F G.Z) (G.smooth hp).1
    ((profileLapse_contDiff P.n).comp_contMDiff (G.smooth_height hp)) hy

theorem LocalLimit.deformed_coordinates (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (e : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ e.chart.target) :
    e.metricInCoordinates (G.deformed hp) y = P.physical e G.F G.Z y := by
  change (Real.exp (P.hChart e G.F G.Z y))^4 • e.metricInCoordinates (G.warped hp) y = _
  rw [G.warped_coordinates hp e hy,← Real.exp_nat_mul]
  norm_num [physical]

theorem LocalLimit.deformed_germ (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (e : SmoothCoordinateChart M) {y : SpatialPoint} (hy : y ∈ e.chart.target) :
    e.metricInCoordinates (G.deformed hp) =ᶠ[𝓝 y] P.physical e G.F G.Z :=
  eventually_of_mem (e.chart.open_target.mem_nhds hy) fun _ h => G.deformed_coordinates hp e h

theorem LocalLimit.deformed_inner (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty)
    (x : M) (v w : SpatialTangent x) :
    (G.deformed hp).metric.inner x v w = Real.exp (4*P.height G.F G.Z x) *
      (data.metric.inner x v w + profileLapse P.n (P.height G.F G.Z x)^2 *
        (mvfderiv (I:=𝓡∂ 3) G.F x v * mvfderiv (I:=𝓡∂ 3) G.F x w)) := by
  change Real.exp (P.height G.F G.Z x) ^ 4 *
    warpedInner data G.F (profileLapse P.n ∘ P.height G.F G.Z) x v w = _
  rw [warpedInner_apply,← Real.exp_nat_mul]
  norm_num

theorem LocalLimit.deformed_zero (G : P.LocalLimit) (hp : ContDiff ℝ (⊤:ℕ∞) P.penalty) (x : M) :
    (G.deformed hp).secondFundamentalForm x = 0 := by
  ext v w
  change Real.exp (P.height G.F G.Z x) ^ 2 * (0:ℝ) = 0
  exact mul_zero _

end JSPPenrose.FixedProfileJet.ExhaustionData
