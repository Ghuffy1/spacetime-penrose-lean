import JSPPenrose.AMOuterFoldIsometry

/-! A reflected smooth metric with prescribed coefficient profiles and exact agreement away from the collar. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter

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

open FoldBox

theorem smoothed_fold [CompactSpace S] (B : FoldBox D g r C) (H : FoldProfile r a f)
    (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hg : ContMDiff I₃ I₁ ∞ g)
    (hn : {p | 0 < g p}.Nonempty) (he : frontier {p | 0 < g p} = {p | g p = 0}) :
    ∃ D' : SmoothInitialData M, ∃ A : BrayFold D' {p | 0 < g p},
      D'.secondFundamentalForm = 0 ∧ A.O ⊆ C.target ∧
      (∀ p ∉ C.target, ∀ᶠ y in 𝓝 p, D'.metric.inner y = D.metric.inner y) ∧
      ∀ b x, x ∈ (B.localChart b).chart.target →
        (B.localChart b).metricInCoordinates D' x =
          (B.localChart b).metricInCoordinates D (FoldBox.retime f x) := by
  obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhds_iff.mp H.even
  let A : BrayFold (B.smoothData H) {p | 0 < g p} := {
    O := C.target ∩ {p | |g p| < ε}
    R := move C reflectTime
    open_side := isOpen_lt continuous_const hg.continuous
    seed := hn
    side_interior := fun p _ => hi p
    open_room := C.open_target.inter (isOpen_lt hg.continuous.abs continuous_const)
    interior := fun p _ => hi p
    front := by
      rw [he]
      exact fun p hp => ⟨B.covers hp,by simpa [show g p = 0 from hp]⟩
    stable := by
      intro p hp
      refine ⟨B.flip_target hp.1,?_⟩
      rw [mem_setOf_eq,B.flip_time hp.1,abs_neg]
      exact hp.2
    twice := fun _ h => B.flip_twice h.1
    fixed := by
      rw [he]
      exact fun _ h => B.flip_fixed h
    positive := fun _ h => B.flip_positive h.1 hg he
    smooth := fun _ h => B.flip_smooth h.1
    agreement := fun p h => B.flip_agreement H hg h.1
      (hδ (by rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact h.2))
  }
  exact ⟨B.smoothData H,A,rfl,fun _ h => h.1,fun _ h => B.field_glue H h,
    fun b _ hx => B.smoothData_coord H b hx⟩

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
