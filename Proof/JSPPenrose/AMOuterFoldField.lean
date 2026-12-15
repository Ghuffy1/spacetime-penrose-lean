import JSPPenrose.AMOuterFoldDifferential
import JSPPenrose.EndTransport

/-! The modified intrinsic metric uses the differential of a constant shift at each point. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter.FoldBox

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {S : Type v} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
    {C : OpenPartialHomeomorph (ℝ × S) M} {g : M → ℝ} {D : SmoothInitialData M}
    {f : ℝ → ℝ} {r a s t : ℝ} {p : M} {b z : S} {x y w : SpatialPoint}

open NormalCollarChart
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
local notation "I₃" => (𝓡∂ 3)
local notation "I₂" => (𝓡 2)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "P₃" => ModelWithCorners.prod 𝓘(ℝ,ℝ) (𝓡 2)
local notation "E₃" => 𝓘(ℝ,SpatialPoint)
local notation "V" => SpatialPoint
local notation "e₀" => spatialDirection 0

open CoordinateInitialData

def field (_B : FoldBox D g r C) (f : ℝ → ℝ) : IntrinsicTensorField M := by
  classical
  exact fun p => if p ∈ C.target then
    SmoothMetricPullback.form (I:=I₃) D.metric (slide C (f (g p)-g p)) p else D.metric.inner p

variable (B : FoldBox D g r C)
include B

theorem field_pull (H : FoldProfile r a f) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) (v w : V) :
    B.field f ((B.localChart b).chart.symm x) ((B.localChart b).inverseDifferential x v)
      ((B.localChart b).inverseDifferential x w) =
      Robinson.SmoothFlow.form (B.localChart b) D (retime f x) v w := by
  have ht : (B.localChart b).chart.symm x ∈ C.target := ((B.localChart b).chart.map_target hx).1
  rw [field,if_pos ht,B.chart_time b hx]
  exact B.slide_inner (a:=f (x 0)-x 0) b hx (by simpa using H.maps (B.chart_range b hx)) v w

theorem field_chart (H : FoldProfile r a f) (b : S)
    (hp : p ∈ (B.localChart b).chart.source) :
    B.field f p = form (B.localChart b) ((B.localChart b).metricInCoordinates D ∘ retime f) p := by
  let c := B.localChart b
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ c.chart.target, c.chart.symm x = p :=
    ⟨c.chart p,c.chart.map_source hp,c.chart.left_inv hp⟩
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  let e := c.coordinateBasis hx
  rw [← e.sum_repr v,← e.sum_repr w]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [e,c,(B.localChart b).coordinateBasis_apply,form_inverseDifferential (B.localChart b) _ hx,matrixForm_direction,
    B.field_pull H b hx, Robinson.SmoothFlow.form_at]
  rfl

theorem field_smooth_chart (H : FoldProfile r a f) (b : S) :
    ContDiffOn ℝ ∞ ((B.localChart b).metricInCoordinates D ∘ retime f)
      (B.localChart b).chart.target :=
  fun x hx => (((B.localChart b).metricInCoordinates_contDiffAt D (B.target_retime H b hx)).comp x
    (smooth_retime H.smooth).contDiffAt).contDiffWithinAt

theorem field_positive_chart (H : FoldProfile r a f) (b : S) :
    ∀ x ∈ (B.localChart b).chart.target, ((B.localChart b).metricInCoordinates D (retime f x)).PosDef :=
  fun _ hx => (B.localChart b).metricInCoordinates_posDef D (B.target_retime H b hx)

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
