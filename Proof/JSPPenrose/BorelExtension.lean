import JSPPenrose.BorelSeries
import JSPPenrose.BorelCoefficient
import JSPPenrose.BorelZero

/-! A local smooth extension across the boundary, with equality on the closed half-space. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow.Face.Jets
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (A : Face E) {f g : E → F} {x : E}


variable [FiniteDimensional ℝ E] [HasContDiffBump E]

theorem cutoff (hf : ∀ᶠ y in 𝓝[half A] x, ContDiffWithinAt ℝ ∞ f (half A) y) :
    ∃ u : E → F, ContDiffOn ℝ ∞ u (half A) ∧ HasCompactSupport u ∧ u =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf)
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨(b : E → ℝ) • f,?_,b.hasCompactSupport.smul_right,?_⟩
  · intro y hy
    by_cases h : y ∈ tsupport b
    · rw [b.tsupport_eq] at h
      have hz : y ∈ ball x r := (mem_closedBall.mp h).trans_lt (half_lt_self hr)
      exact b.contDiffAt.contDiffWithinAt.smul (hs hz hy)
    · apply ContDiffAt.contDiffWithinAt
      refine (contDiffAt_const (c := (0:F))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      change b z • f z = 0
      rw [hz,Pi.zero_apply,zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y • f y = f y
    rw [hy,Pi.one_apply,one_smul]

variable [CompleteSpace F]

lemma extend_compact (hf : ContDiffOn ℝ ∞ f (half A)) (hc : HasCompactSupport f) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ EqOn G f (half A) := by
  choose u hs ht hm using summand A hf hc
  obtain ⟨H,hH,hj⟩ := realize A (b := fun n => jet A f n) hs ht hm
  have hz : Flat A (f - H) := by
    intro n x hx
    rw [jet_sub A hf hH.contDiffOn n (on A hx),Pi.sub_apply,hj n x hx,sub_self]
  have he := outside_smooth A (hf.sub hH.contDiffOn) hz
  refine ⟨outside A (f-H) + H,he.add hH,?_⟩
  intro x hx
  rw [Pi.add_apply,outside_eq A _ hx,Pi.sub_apply,sub_add_cancel]

theorem extend_smooth (hf : ∀ᶠ y in 𝓝[half A] x, ContDiffWithinAt ℝ ∞ f (half A) y) :
    ∃ G : E → F, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝[half A] x] f := by
  obtain ⟨u,hs,hc,he⟩ := cutoff A hf
  obtain ⟨G,hG,h⟩ := extend_compact A hs hc
  refine ⟨G,hG,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hys
  exact (h hys).trans hy

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
