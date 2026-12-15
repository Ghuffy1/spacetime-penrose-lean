import JSPPenrose.AMOuterFoldReflect

/-! The intrinsic collar involution fixes the seam and exchanges its two sides. -/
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
variable (B : FoldBox D g r C)
include B

theorem flip_source (hp : p ∈ C.target) :
    (reflectTime (C.symm p).1,(C.symm p).2) ∈ C.source :=
  (B.mem_source _).mpr (reflect_mem (B.time_range hp))

theorem flip_target (hp : p ∈ C.target) : move C reflectTime p ∈ C.target :=
  C.map_source (B.flip_source hp)

theorem flip_time (hp : p ∈ C.target) : g (move C reflectTime p) = -g p := by
  rw [B.time_eq (B.flip_target hp),B.time_eq hp,move,C.left_inv (B.flip_source hp)]
  rfl

theorem flip_twice (hp : p ∈ C.target) : move C reflectTime (move C reflectTime p) = p := by
  have he : C.symm (move C reflectTime p) = (reflectTime (C.symm p).1,(C.symm p).2) :=
    C.left_inv (B.flip_source hp)
  rw [move,he]
  simp only [reflectTime,neg_neg,Prod.mk.eta,C.right_inv hp]

theorem flip_fixed (hz : g p = 0) : move C reflectTime p = p := by
  have hp : p ∈ C.target := B.covers hz
  rw [B.time_eq hp] at hz
  have he : reflectTime (C.symm p).1 = (C.symm p).1 := by simp [reflectTime,hz]
  rw [move,he,Prod.mk.eta,C.right_inv hp]

theorem flip_smooth (hp : p ∈ C.target) : ContMDiffAt I₃ I₃ ∞ (move C reflectTime) p := by
  have hs := B.chart_cover hp
  exact (step_smooth _ hs (B.target_reflect _ ((B.localChart _).chart.map_source hs))
    reflect_smooth.contDiffAt).congr_of_eventuallyEq (B.move_eq _ hs _)

theorem flip_positive (hp : p ∈ C.target) (hg : ContMDiff I₃ I₁ ∞ g)
    (he : frontier {q | 0 < g q} = {q | g q = 0}) :
    move C reflectTime p ∈ {q | 0 < g q} ↔ p ∉ closure {q | 0 < g q} := by
  rw [mem_setOf_eq,B.flip_time hp,neg_pos]
  constructor
  · intro h hh
    have hc : closure {q | 0 < g q} ⊆ {q | 0 ≤ g q} :=
      closure_minimal (fun q hq => (show 0 < g q from hq).le) (isClosed_le continuous_const hg.continuous)
    exact h.not_ge (hc hh)
  · intro h
    by_contra! hn
    rcases lt_or_eq_of_le hn with hq | hq
    · exact h (subset_closure hq)
    · apply h
      apply frontier_subset_closure
      rwa [he,mem_setOf_eq,eq_comm]

end AMOuter.FoldBox
end JSPPenrose.FixedProfileJet.ExhaustionData
