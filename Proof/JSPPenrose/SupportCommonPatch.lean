import JSPPenrose.SupportMarginal

/-! Comparison charts on an open overlap of two initial data manifolds where the metric and the second fundamental form agree. -/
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


open CompactFlatHessian IntrinsicFixedProfileSecondMap


open Exterior
variable {c : SmoothCoordinateChart M} {f : M → ℝ} {y : SpatialPoint}
  {s k : ℝ} {Ω D : Set M} {p : M}

variable {E K : Set M} {φ : SpatialPoint → ℝ}

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {e : SmoothCoordinateChart N}
  {L : Set M} {F A H : Set N}

structure CommonPatch (data : SmoothInitialData M) (base : SmoothInitialData N) where
  map : OpenPartialHomeomorph M N
  smooth : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map map.source
  back : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ map.symm map.target
  metric : ∀ q ∈ map.target, ∀ v w : SpatialTangent q,
    data.metric.inner (map.symm q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map.symm q v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map.symm q w) = base.metric.inner q v w
  tensor : ∀ q ∈ map.target, ∀ v w : SpatialTangent q,
    data.secondFundamentalForm (map.symm q) (mfderiv (𝓡∂ 3) (𝓡∂ 3) map.symm q v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) map.symm q w) = base.secondFundamentalForm q v w

variable (P : CommonPatch data base)

def CommonPatch.chart (e : SmoothCoordinateChart N) : SmoothCoordinateChart M where
  chart := P.map.trans e.chart
  chart_smooth := e.chart_smooth.comp (P.smooth.mono (fun _ h => h.1)) (fun _ h => h.2)
  inverse_smooth := P.back.comp (e.inverse_smooth.mono (fun _ h => h.1)) (fun _ h => h.2)

theorem CommonPatch.pull_target (hy : y ∈ e.chart.target) (hp : e.chart.symm y ∈ P.map.target) :
    y ∈ (P.chart e).chart.target := ⟨hy,hp⟩

theorem CommonPatch.inverse (e : SmoothCoordinateChart N) (y : SpatialPoint) :
    (P.chart e).chart.symm y = P.map.symm (e.chart.symm y) := rfl

theorem CommonPatch.differential (hy : y ∈ (P.chart e).chart.target) (v : SpatialPoint) :
    (P.chart e).inverseDifferential y v =
      mfderiv (𝓡∂ 3) (𝓡∂ 3) P.map.symm (e.chart.symm y) (e.inverseDifferential y v) := by
  have hd := (e.inverse_smooth.contMDiffAt (e.chart.open_target.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have hd' := (P.back.contMDiffAt (P.map.open_target.mem_nhds hy.2)).mdifferentiableAt (by simp)
  exact congrArg (fun L => L v) (mfderiv_comp y hd' hd)

theorem CommonPatch.chart_metric (hy : y ∈ (P.chart e).chart.target) :
    (P.chart e).metricInCoordinates data y = e.metricInCoordinates base y := by
  ext i j
  rw [metricInCoordinates,P.differential hy,P.differential hy]
  exact P.metric _ hy.2 _ _

theorem CommonPatch.chart_tensor (hy : y ∈ (P.chart e).chart.target) :
    (P.chart e).tensorInCoordinates data y = e.tensorInCoordinates base y := by
  ext i j
  rw [tensorInCoordinates,P.differential hy,P.differential hy]
  exact P.tensor _ hy.2 _ _

theorem CommonPatch.expansion (hy : y ∈ (P.chart e).chart.target)
    (s : ℝ) (φ : SpatialPoint → ℝ) :
    chartExpansion data (P.chart e) s φ y = chartExpansion base e s φ y := by
  apply test_germ _ (P.chart_tensor hy) EventuallyEq.rfl
  exact ((P.chart e).chart.open_target.eventually_mem hy).mono fun _ hz => P.chart_metric hz

end JSPPenrose.FixedProfileJet.ExhaustionData
