import JSPPenrose.SeamFirstIntegral

/-! Smooth recovery of transported data for a transverse field with a smooth source. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option synthInstance.maxHeartbeats 140000
variable {x : E}

variable [CompleteSpace E] [CompleteSpace F] [HasContDiffBump E]
    {W : E → E} {T : E → ℝ} {f b : E → F}

theorem extend_transport (hW : SmoothNear W x) (hb : SmoothNear b x) (hx : T x = 0)
    (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ T y ∧ 0 < fderiv ℝ T y (W y) ∧
      (0 < T y → ContDiffAt ℝ ∞ f y ∧ fderiv ℝ f y (W y) = b y)) :
    ∃ g : E → F, SmoothNear g x ∧ ∀ᶠ y in 𝓝 x, 0 < T y → g y = f y := by
  obtain ⟨U,hU,hu⟩ := global_rep hW
  obtain ⟨B,hB,hb'⟩ := global_rep hb
  let A := fun z : E × F => (U z.1,B z.1)
  let R := fun z : E × F => T z.1
  let a := fun z : E × F => f z.1 - z.2
  have ha : ContDiff ℝ ∞ A := (hU.comp contDiff_fst).prodMk (hB.comp contDiff_fst)
  have hd : ∀ᶠ z in 𝓝 (x,(0:F)), DifferentiableAt ℝ R z ∧ 0 < fderiv ℝ R z (A z) ∧
      (0 < R z → ContDiffAt ℝ ∞ a z ∧ fderiv ℝ a z (A z) = 0) := by
    have hf : Tendsto Prod.fst (𝓝 (x,(0:F))) (𝓝 x) := continuousAt_fst
    filter_upwards [hf.eventually h,hf.eventually hu,hf.eventually hb'] with z hz h1 h2
    have hl := (fst ℝ E F).hasFDerivAt (x := z)
    have hm := (snd ℝ E F).hasFDerivAt (x := z)
    have hr := hz.1.hasFDerivAt.comp z hl
    refine ⟨hr.differentiableAt,?_,?_⟩
    · change 0 < fderiv ℝ (T ∘ Prod.fst) z (A z)
      rw [hr.fderiv]
      change 0 < fderiv ℝ T z.1 (U z.1)
      rw [h1]
      exact hz.2.1
    intro ht
    obtain ⟨hc,he⟩ := hz.2.2 ht
    refine ⟨(hc.comp z contDiffAt_fst).sub contDiffAt_snd,?_⟩
    have hk : HasFDerivAt a _ z :=
      (((hc.differentiableAt (by simp)).hasFDerivAt.comp z hl).sub hm)
    rw [hk.fderiv]
    change fderiv ℝ f z.1 (U z.1) - B z.1 = 0
    rw [h1,h2,he,sub_self]
  obtain ⟨g,hg,he⟩ := extend_invariant (x := (x,(0:F))) (T := R) (f := a) ha hx hd
  have hc : ContDiff ℝ ∞ (fun y : E => (y,(0:F))) := contDiff_id.prodMk contDiff_const
  refine ⟨fun y => g (y,0),?_,?_⟩
  · exact (hc.continuous.continuousAt.eventually hg).mono fun y hy =>
      hy.comp y hc.contDiffAt
  exact (hc.continuous.continuousAt.eventually he).mono fun y hy hy' =>
    (hy hy').trans (sub_zero _)

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
