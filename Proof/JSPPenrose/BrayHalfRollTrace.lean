import JSPPenrose.BrayHalfRollTube
import JSPPenrose.BrayHalfRollSign
import JSPPenrose.BrayHalfRollScalar

/-! Negative mean curvature is the strict sign needed by the chart comparison. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfRollTraceMeas : MeasurableSpace M := borel M
local instance BrayHalfRollTraceBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)

namespace Smoothing
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter
open _root_.JSPPenrose.FixedProfileJet.ExhaustionData.AMOuter.FoldBox
open JSPPenrose.BrayHalf.Rounding NormalCollarChart
open FixedProfileJet.Exterior

variable [T2Space M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {J : OpenPartialHomeomorph (ℝ × S) M} {D D₁ D₂ : SmoothInitialData M}
  {r a δ ε B E R q : ℝ} {φ : M → ℝ} {c : SmoothCoordinateChart M}
  {x y : SpatialPoint} {b z : S}

omit [T2Space M] in
theorem symmetric (D : SmoothInitialData M) (c : SmoothCoordinateChart M) (x : SpatialPoint) :
    (c.metricInCoordinates D x).IsSymm := by
  ext i j
  exact c.metricInCoordinates_symmetric D x j i

theorem negative_trace (H : FoldBox D g r J) (hg : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ g)
    (hm : ∀ p, g p = 0 → D.levelMeanCurvature g p < 0)
    (hx : x ∈ (H.localChart b).chart.target) (ht : x 0 = 0) :
    Rounding.trace ((H.localChart b).metricInCoordinates D) x < 0 := by
  let c := H.localChart b
  have he : (g ∘ c.chart.symm) =ᶠ[𝓝 x] Rounding.time := by
    filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
    exact H.chart_time b hy
  have hs : ContMDiffAt I₃ 𝓘(ℝ,ℝ) 2 g (c.chart.symm x) := (hg _).of_le (by simp)
  have hn := chartExpansion_intrinsic D 0 (c:=c) hx hs
  rw [chartExpansion,time_germ he,zero_mul,add_zero] at hn
  apply test_sign (A:=c.tensorInCoordinates D) (c.metricInCoordinates_posDef D hx)
    (Eventually.of_forall (symmetric D c))
  · filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
    exact H.orthogonal hg b hy
  exact hn.trans_lt (hm _ ((H.chart_time b hx).trans ht))

end Smoothing
end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
