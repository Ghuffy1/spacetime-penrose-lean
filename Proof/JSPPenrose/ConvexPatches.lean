import JSPPenrose.SegmentMoment
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Connected.Clopen

/-! Convex compact patches, smooth cutoffs and normalized bumps in Euclidean space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative

structure Patch (Ω K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  inside : K ⊆ Ω

variable {Ω K : Set E} {x : E}

theorem patch_around (ho : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ K, Patch Ω K ∧ x ∈ interior K := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  exact ⟨closedBall x r, ⟨isCompact_closedBall x r,convex_closedBall x r,hs⟩,
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds x hr)⟩

theorem cutoff_around (hx : x ∈ interior K) :
    ∃ a : Source, tsupport a.fn ⊆ K ∧ ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, a y = 1 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  let a : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  refine ⟨⟨a,a.contDiff,a.hasCompactSupport⟩,?_,ball x (r/2),isOpen_ball,
    mem_ball_self (half_pos hr),fun y hy => a.one_of_mem_closedBall (ball_subset_closedBall hy)⟩
  change tsupport (⇑a) ⊆ K
  rw [a.tsupport_eq]
  exact hs

theorem bump_around (hx : x ∈ interior K) :
    ∃ g : Source, tsupport g.fn ⊆ K ∧ g.total = 1 := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hx)
  let a : ContDiffBump x := ⟨r/2,r,by linarith,by linarith⟩
  refine ⟨⟨a.normed volume,a.contDiff_normed,a.hasCompactSupport_normed⟩,?_,a.integral_normed⟩
  change tsupport (a.normed volume) ⊆ K
  rw [a.tsupport_normed_eq]
  exact hs

end JSPPenrose.RestCorrection
