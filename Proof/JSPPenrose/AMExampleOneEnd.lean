import JSPPenrose.SchwarzExampleBase
import JSPPenrose.AMOuterSingleEnd

/-! The proper position map exhausts either example by compact sets with connected exteriors. Exactly one topological end remains even when compact components are present. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)


local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "I₁" => 𝓘(ℝ,ℝ)
local notation "H₃" => EuclideanHalfSpace 3
open scoped Classical

namespace Base

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H₃ X] [IsManifold I₃ ∞ X]
    (B : Base X)

theorem tail_radius {R : ℝ} (hR : 1 ≤ R) :
    B.e.outerTail R = (B.x ⁻¹' closedBall 0 R)ᶜ := by
  ext x
  rw [mem_compl_iff,mem_preimage,mem_closedBall,dist_zero_right,not_le]
  constructor
  · rintro ⟨v,hv,rfl⟩
    have ht : v ∈ B.e.chart.target := by
      rw [B.e.chart_target,B.rad]
      exact hR.trans_lt hv
    rw [← B.chart (B.e.chart.map_target ht),B.e.chart.right_inv ht]
    exact hv
  · intro hx
    have hc : x ∈ B.C := by
      by_contra h
      obtain ⟨a,ha,ha'⟩ := B.other
      rw [ha' x h,ha] at hx
      exact hx.not_ge hR
    have hs : x ∈ B.e.chart.source := by
      rw [B.e.chart_source,B.core,B.boundary]
      rintro (⟨_,h⟩|h)
      · exact (hR.trans_lt hx).ne' h
      · exact h hc
    refine ⟨B.e.chart x,?_,B.e.chart.left_inv hs⟩
    change R < ‖B.e.chart x‖
    rwa [B.chart hs]

include B

theorem compact_exhaustion (K : Set X) (hK : IsCompact K) :
    ∃ L : Set X, IsCompact L ∧ K ⊆ L ∧ IsConnected Lᶜ := by
  obtain ⟨R,hR⟩ := hK.bddAbove_image B.regular.continuous.norm.continuousOn
  refine ⟨B.x ⁻¹' closedBall 0 (max 1 R),B.proper.isCompact_preimage
    (isCompact_closedBall _ _),?_,?_⟩
  · intro x hx
    rw [mem_preimage,mem_closedBall,dist_zero_right]
    exact le_trans (hR ⟨x,hx,rfl⟩) (le_max_right _ _)
  · rw [← B.tail_radius (le_max_left _ _)]
    exact ⟨B.e.outerTail_nonempty _,B.e.outerTail_isPreconnected (by rw [B.rad]; exact le_max_left _ _)⟩

theorem hasOneEnd : HasOneEnd X := by
  constructor
  · intro hu
    obtain ⟨_,_,hsub,⟨x,hx⟩,_⟩ := B.compact_exhaustion univ hu
    exact hx (hsub (mem_univ x))
  intro K hK
  obtain ⟨L,hL,hsub,hconn⟩ := B.compact_exhaustion K hK
  exact ⟨L,hL,hsub,fun _ hx _ hy => hconn.isPreconnected.subset_connectedComponentIn hx
    (compl_subset_compl.mpr hsub) hy⟩

end Base

end SchwarzExample
end JSPPenrose.FixedProfileJet.ExhaustionData
