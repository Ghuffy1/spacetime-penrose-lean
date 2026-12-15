import JSPPenrose.AMOuterFoldMove
import JSPPenrose.LocalSmoothMetricPullback

/-! Bilinear pullbacks in a chart for local conjugacies on the collar. -/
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

open Robinson.SmoothFlow
variable (c : SmoothCoordinateChart M)

theorem push_pull (hx : x ∈ c.chart.target) (v : V) :
    push c (c.chart.symm x) (c.inverseDifferential x v) = v :=
  DFunLike.congr_fun (c.chart_differentiable.comp_symm_deriv hx) v

theorem conj_inner (D : SmoothInitialData M) {m : M → M} {F : V → V}
    (hx : x ∈ c.chart.target) (hy : F x ∈ c.chart.target)
    (hf : ContDiffAt ℝ ∞ F x) (he : m =ᶠ[𝓝 (c.chart.symm x)] step c F)
    (v w : V) :
    SmoothMetricPullback.form (I:=I₃) D.metric m (c.chart.symm x)
      (c.inverseDifferential x v) (c.inverseDifferential x w) =
      form c D (F x) (fderiv ℝ F x v) (fderiv ℝ F x w) := by
  have hv : SmoothMetricPullback.form (I:=I₃) D.metric m (c.chart.symm x) =
      SmoothMetricPullback.form (I:=I₃) D.metric (step c F) (c.chart.symm x) := by
    unfold SmoothMetricPullback.form SmoothMetricPullback.tensor
    rw [he.mfderiv_eq,he.eq_of_nhds]
    rfl
  rw [hv,SmoothMetricPullback.form_apply,step_metric c D (c.chart.map_target hx)
    (F:=F) (by rwa [c.chart.right_inv hx]) (by rwa [c.chart.right_inv hx]),c.chart.right_inv hx,
    push_pull c hx,push_pull c hx]

variable (B : FoldBox D g r C)
include B

theorem slide_inner (b : S) (hx : x ∈ (B.localChart b).chart.target)
    (hs : x 0 + a ∈ Ioo (-r) r) (v w : V) :
    SmoothMetricPullback.form (I:=I₃) D.metric (slide C a) ((B.localChart b).chart.symm x)
      ((B.localChart b).inverseDifferential x v) ((B.localChart b).inverseDifferential x w) =
      form (B.localChart b) D (shift a x) v w := by
  have hm := B.slide_eq b ((B.localChart b).chart.map_target hx) a
  have ht : shift a x ∈ (B.localChart b).chart.target := by
    rw [← plus_shift]
    exact B.target_setTime b hx hs
  rw [conj_inner _ D hx ht (smooth_shift a).contDiffAt hm,deriv_shift]
  rfl

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
