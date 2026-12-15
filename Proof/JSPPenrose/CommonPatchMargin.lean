import JSPPenrose.JoinedSheetSeparation

/-! Both constraint densities and the trace can be transported by a common patch on the open sheet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {c : SmoothCoordinateChart M}
    {f : M → ℝ} {p : M}


open SmoothCoordinateChart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {base : SmoothInitialData N} {g₀ : N → ℝ}
    {e : SmoothCoordinateChart N} {q : N}

open Exterior RestCorrection
variable {altered aux : SmoothInitialData N}
    {s k b μ w a Δ δ : ℝ} {Ω L : Set M} {K H A F U C E : Set N}
    {π₀ : M → N}

open AsymptoticEnd

theorem CommonPatch.trace (B : CommonPatch data base) (hq : q ∈ B.map.target) :
    traceValue data (B.map.symm q) = traceValue base q :=
  (trace_identification base data (p:=q) (q:=B.map.symm q)
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) B.map.symm q).toLinearMap
    (fun v w => (B.metric _ hq v w).symm)
    (fun v w => (B.tensor _ hq v w).symm)).symm

theorem CommonPatch.margin_chart (B : CommonPatch data base)
    {y : SpatialPoint} (hy : y ∈ (B.chart e).chart.target) :
    constraintMargin data ((B.chart e).chart.symm y) = constraintMargin base (e.chart.symm y) := by
  have hh : y ∈ e.chart.target := hy.1
  have hg : (B.chart e).metricInCoordinates data =ᶠ[𝓝 y] e.metricInCoordinates base :=
    ((B.chart e).chart.open_target.eventually_mem hy).mono fun _ h => B.chart_metric h
  have ht : (B.chart e).tensorInCoordinates data =ᶠ[𝓝 y] e.tensorInCoordinates base :=
    ((B.chart e).chart.open_target.eventually_mem hy).mono fun _ h => B.chart_tensor h
  have he := energyDensity_congr hg ht
  have hm := momentumNormSq_congr hg ht
  unfold constraintMargin
  rw [(B.chart e).intrinsicEnergyDensity_eq_coordinates _ hy,
    (B.chart e).intrinsicMomentumNormSq_eq_coordinates _ hy,
    e.intrinsicEnergyDensity_eq_coordinates _ hh,e.intrinsicMomentumNormSq_eq_coordinates _ hh,he,hm]

theorem CommonPatch.margin (B : CommonPatch data base) (hq : q ∈ B.map.target)
    (hi : (𝓡∂ 3).IsInteriorPoint q) :
    constraintMargin data (B.map.symm q) = constraintMargin base q := by
  let c := interiorSmoothCoordinateChart q
  have hq' : q ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have ht := B.pull_target (c.chart.map_source hq') (by rwa [c.chart.left_inv hq'])
  have he := B.margin_chart ht
  rwa [B.inverse,c.chart.left_inv hq'] at he

end JSPPenrose.FixedProfileJet.ExhaustionData
