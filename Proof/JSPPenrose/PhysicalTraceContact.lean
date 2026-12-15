import JSPPenrose.PhysicalTraceFamily
import JSPPenrose.TraceContactLimit

/-! The surface expansion at a limit of lower contacts with monotone functions of the signed trace. -/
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

open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Bornology Exterior

variable {P} {e : SmoothCoordinateChart M} {x : ℕ → SpatialPoint}

variable (T : TraceFamily data) {s k : ℝ} {Ω : Set M}
  {c : SmoothCoordinateChart M} {φ : SpatialPoint → ℝ} {y : SpatialPoint}


def chartExpansion (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (s : ℝ) (φ : SpatialPoint → ℝ) :=
  levelTest (c.metricInCoordinates data) (c.tensorInCoordinates data) s φ

omit [T2Space M] in
theorem chartExpansion_continuous (data : SmoothInitialData M) (hy : y ∈ c.chart.target)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0) (s : ℝ) :
    ContinuousAt (chartExpansion data c s φ) y :=
  levelTest_continuous (c.metricInCoordinates_contDiffAt data hy)
    (c.metricInCoordinates_posDef data hy) (c.tensorInCoordinates_contDiffAt data hy).continuousAt
    hφ hv s

theorem TraceFamily.contact_bound {ψ : ℝ → ℝ} {j : ℕ → ℕ} {u : ℝ}
    (hs : |s| = 1) (hy : y ∈ c.chart.target) (hx : ∀ i, x i ∈ c.chart.target)
    (hφ : ContDiffAt ℝ 2 φ y) (hv : grad φ y ≠ 0)
    (hφ' : ∀ i, ContDiffAt ℝ 2 φ (x i)) (hv' : ∀ i, grad φ (x i) ≠ 0)
    (hψ : ContDiff ℝ 2 ψ) (hmono : Monotone ψ)
    (hm : ∀ i, IsLocalMax (fun p => φ p - ψ (T.u s (j i) (c.chart.symm p))) (x i))
    (hj : Tendsto j atTop atTop) (hl : Tendsto x atTop (𝓝 y))
    (hu : Tendsto (fun i => T.u s (j i) (c.chart.symm (x i))) atTop (𝓝 u)) :
    chartExpansion data c s φ y ≤ u := by
  refine contact_limit (fun i => (T.G (j i)).trace_at c (hx i)) (fun i => (T.Q (j i)).hτ) hs
    (c.metricInCoordinates_contDiffAt data hy) (c.metricInCoordinates_posDef data hy)
    (c.tensorInCoordinates_contDiffAt data hy).continuousAt hφ hv hφ' hv' hψ hmono hm hl hu ?_
  exact (T.ratios hj (fun i => c.chart.symm (x i))).congr fun i =>
    ((T.G (j i)).chart_ratio c (hx i)).symm

end JSPPenrose.FixedProfileJet.ExhaustionData
