import JSPPenrose.AMOuterFoldGlue

/-! Smooth positive metric obtained by changing only the time index of all collar coefficients. -/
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
variable [CompactSpace S]
variable (B : FoldBox D g r C)

set_option synthInstance.maxHeartbeats 150000 in
def smoothData (H : FoldProfile r a f) : SmoothInitialData M where
  metric := {
    inner := B.field f
    symm p := by
      by_cases h : p ∈ C.target
      · have hs := B.chart_cover h
        rw [B.field_chart H _ hs]
        exact form_symmetric _ _ (fun x hx => (B.field_positive_chart H _ x hx).isHermitian.isSymm) hs
      · rw [field,ite_eq_right h]
        exact D.metric.symm p
    pos p := by
      by_cases h : p ∈ C.target
      · have hs := B.chart_cover h
        rw [B.field_chart H _ hs]
        exact form_pos _ _ (B.field_positive_chart H _) hs
      · rw [field,ite_eq_right h]
        exact D.metric.pos p
    isVonNBounded p := by
      by_cases h : p ∈ C.target
      · have hs := B.chart_cover h
        rw [B.field_chart H _ hs]
        exact form_isVonNBounded _ _ (B.field_positive_chart H _) hs
      · rw [field,ite_eq_right h]
        exact D.metric.isVonNBounded p
    contMDiff := B.field_smooth H
  }
  secondFundamentalForm := 0
  tensor_symmetric _ _ _ := rfl
  tensor_smooth := Bundle.contMDiff_zeroSection ℝ
    (fun p : M => SpatialTangent p →L[ℝ] SpatialTangent p →L[ℝ] ℝ)
  compact_boundary := D.compact_boundary

include B
theorem smoothData_coord (H : FoldProfile r a f) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) :
    (B.localChart b).metricInCoordinates (B.smoothData H) x =
    (B.localChart b).metricInCoordinates D (retime f x) := by
  ext i j
  exact (B.field_pull H b hx (spatialDirection i) (spatialDirection j)).trans
    (Robinson.SmoothFlow.form_at _ _ _ _ _)

theorem smoothData_form (H : FoldProfile r a f) (b : S)
    (hx : x ∈ (B.localChart b).chart.target) :
    Robinson.SmoothFlow.form (B.localChart b) (B.smoothData H) x =
      Robinson.SmoothFlow.form (B.localChart b) D (retime f x) := by
  rw [Robinson.SmoothFlow.form,B.smoothData_coord H b hx]
  rfl

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
