import JSPPenrose.ShellJets
import JSPPenrose.ConvexPatches
import JSPPenrose.EuclideanAnnulus

/-! A smooth radial cutoff whose derivatives are all supported in the closed transition annulus. -/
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

def band : Set E := {x | 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 3}

theorem compact_band : IsCompact band := by
  have he : band = {x : E | 2 ≤ ‖x‖} ∩ closedBall 0 3 := by
    ext x
    simp [band,mem_closedBall]
  rw [he]
  exact (isCompact_closedBall (0:E) 3).inter_left (isClosed_le continuous_const continuous_norm)

theorem band_inside : band ⊆ shell 1 4 := by
  rintro x ⟨h₁,h₂⟩
  exact ⟨by linarith, by linarith⟩

def transition : ContDiffBump (0:E) := ⟨2,3,by norm_num,by norm_num⟩

def cut : Source := ⟨transition,transition.contDiff,transition.hasCompactSupport⟩

theorem cut_nonneg (x : E) : 0 ≤ cut x := transition.nonneg

theorem cut_le (x : E) : cut x ≤ 1 := transition.le_one

theorem cut_inner {x : E} (hx : ‖x‖ ≤ 2) : cut x = 1 :=
  transition.one_of_mem_closedBall (by simpa [transition,mem_closedBall] using hx)

theorem cut_outer {x : E} (hx : 3 ≤ ‖x‖) : cut x = 0 := by
  by_contra h
  have ht : x ∈ Function.support (⇑transition) := h
  rw [transition.support_eq] at ht
  have hz : ‖x‖ < 3 := by simpa [transition,mem_ball] using ht
  exact hx.not_gt hz

theorem cut_support : tsupport cut.fn ⊆ closedBall 0 3 := by
  change tsupport (⇑transition) ⊆ _
  rw [transition.tsupport_eq]
  exact Subset.rfl

theorem cut_derivative_support (i : I) : tsupport (∂ₑ i cut.fn) ⊆ band := by
  refine closure_minimal ?_ compact_band.isClosed
  intro x hx
  have hu := cut_support (partial_support cut.fn i (subset_tsupport _ hx))
  refine ⟨?_,by simpa [mem_closedBall] using hu⟩
  by_contra! hn
  have he : cut.fn =ᶠ[𝓝 x] (fun _ => 1) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    exact cut_inner (le_of_lt hy)
  exact hx (by simp [partialDerivative,he.fderiv_eq])

end JSPPenrose.RestCorrection
