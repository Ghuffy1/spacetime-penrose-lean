import JSPPenrose.AMOuterFoldData
import JSPPenrose.AMOuterFoldFlip

/-! Evenness gives the isometry relation for the full ambient tensor on a neighborhood of the seam. -/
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
variable [CompactSpace S]
variable (B : FoldBox D g r C)
include B

theorem flip_pair (H : FoldProfile r a f) (hg : ContMDiff I₃ I₁ ∞ g) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) (he : f (-(x 0)) = f (x 0)) (v w : V) :
    SmoothMetricPullback.form (I:=I₃) (B.smoothData H).metric (move C reflectTime)
      ((B.localChart b).chart.symm x)
      ((B.localChart b).inverseDifferential x v) ((B.localChart b).inverseDifferential x w) =
    (B.smoothData H).metric.inner ((B.localChart b).chart.symm x)
      ((B.localChart b).inverseDifferential x v) ((B.localChart b).inverseDifferential x w) := by
  rw [conj_inner (B.localChart b) _ hx (B.target_reflect b hx) reflect_smooth.contDiffAt
      (B.move_eq b ((B.localChart b).chart.map_target hx) _),
    reflect_diff,B.smoothData_form H b (B.target_reflect b hx),reflect_even he,
    B.reversal_inner hg b (B.target_retime H b hx),← B.smoothData_form H b hx,form_at]

theorem flip_agreement (H : FoldProfile r a f) (hg : ContMDiff I₃ I₁ ∞ g)
    (hp : p ∈ C.target) (he : f (-g p) = f (g p)) :
    FlipAgreement (B.smoothData H) (move C reflectTime) p := by
  obtain ⟨b,hs⟩ : ∃ b : S, p ∈ (B.localChart b).chart.source := ⟨_,B.chart_cover hp⟩
  let c := B.localChart b
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ c.chart.target, c.chart.symm x = p :=
    ⟨c.chart p,c.chart.map_source hs,c.chart.left_inv hs⟩
  refine ⟨rfl,?_⟩
  have hv : Function.Surjective (c.inverseDifferential x) := by
    intro u
    refine ⟨push c (c.chart.symm x) u,?_⟩
    have hu := c.chart_differentiable.symm_comp_deriv hs
    rw [c.chart.right_inv hx] at hu
    exact DFunLike.congr_fun hu u
  intro v w
  obtain ⟨v,rfl⟩ := hv v
  obtain ⟨w,rfl⟩ := hv w
  have hz : f (-(x 0)) = f (x 0) := by
    rw [← B.chart_time b hx]
    exact he
  exact B.flip_pair H hg b hx hz v w

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
