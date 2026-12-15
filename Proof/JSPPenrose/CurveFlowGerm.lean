import JSPPenrose.CurveLocalFlow

/-! The local smooth flow depends only on a smooth germ of the vector field. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] [HasContDiffBump E]
  {f : E → E} {x : E}

omit [FiniteDimensional ℝ E] in
theorem global_field (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ F : E → E, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 x] f := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp h
  let b : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  refine ⟨fun y => b y • f y, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · rw [b.tsupport_eq] at hy
      have hy' : y ∈ ball x r := (mem_closedBall.mp hy).trans_lt (half_lt_self hr)
      exact b.contDiffAt.smul (hs hy')
    · refine (contDiffAt_const (c := (0:E))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      simp only [hz, Pi.zero_apply, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    simp only [hy, Pi.one_apply, one_smul]

theorem germ_flow (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ Φ : E × ℝ → E, Φ (x,0) = x ∧
      ∀ᶠ z in 𝓝 (x,(0:ℝ)), ContDiffAt ℝ ∞ Φ z ∧ Φ (z.1,0) = z.1 ∧
        HasDerivAt (fun t => Φ (z.1,t)) (f (Φ z)) z.2 := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨F,hF,he⟩ := global_field h
  obtain ⟨Φ,hΦ,hv⟩ := local_flow hF x
  have hc := hv.self_of_nhds.1.continuousAt.tendsto
  rw [hΦ] at hc
  refine ⟨Φ,hΦ,?_⟩
  filter_upwards [hv,hc.eventually he] with z hz hh
  rw [← hh]
  exact hz

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
