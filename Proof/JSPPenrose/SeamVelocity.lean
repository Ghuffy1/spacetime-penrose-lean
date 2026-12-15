import JSPPenrose.SeamTransport
import JSPPenrose.SeamSecondDivision

/-! Positive normal speed and transport for a smooth defining function. -/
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
    {W : E → E} {T a : E → ℝ} {f b : E → F}

omit [CompleteSpace E] [HasContDiffBump E] in
lemma transverse (A : Face E) (hx : A.t x = 0) (hW : SmoothNear W x) (hT : SmoothNear T x)
    (ha : ContinuousAt a x) (hp : 0 < a x)
    (h : ∀ᶠ y in 𝓝 x, 0 < A.t y → fderiv ℝ T y (W y) = a y) :
    ∀ᶠ y in 𝓝 x, 0 < fderiv ℝ T y (W y) := by
  have hc : ContinuousAt (fun y => fderiv ℝ T y (W y)) x :=
    (hT.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.clm_apply hW.self_of_nhds.continuousAt
  have he : fderiv ℝ T x (W x) = a x := by
    have hj := (A.approach hx).and_eventually h
    exact tendsto_nhds_unique_of_frequently_eq hc.tendsto ha.tendsto
      (hj.mono fun _ hy => hy.2 hy.1)
  exact hc.eventually (lt_mem_nhds (hp.trans_eq he.symm))

lemma face_transport (A : Face E) (hx : A.t x = 0) (hW : SmoothNear W x)
    (hT : SmoothNear T x) (h0 : T x = 0)
    (hs : ∀ᶠ y in 𝓝 x, 0 < T y ↔ 0 < A.t y)
    (ha : ContinuousAt a x) (hp : 0 < a x) (hb : SmoothNear b x)
    (h : ∀ᶠ y in 𝓝 x, 0 < A.t y → fderiv ℝ T y (W y) = a y ∧
      ContDiffAt ℝ ∞ f y ∧ fderiv ℝ f y (W y) = b y) :
    ∃ g : E → F, SmoothNear g x ∧ ∀ᶠ y in 𝓝 x, 0 < A.t y → g y = f y := by
  have hd := transverse A hx hW hT ha hp (h.mono fun _ h₁ h₂ => (h₁ h₂).1)
  have hk : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ T y ∧ 0 < fderiv ℝ T y (W y) ∧
      (0 < T y → ContDiffAt ℝ ∞ f y ∧ fderiv ℝ f y (W y) = b y) := by
    filter_upwards [hT,hd,hs,h] with y hy hv hi hj
    exact ⟨hy.differentiableAt (by simp),hv,fun ht => (hj (hi.mp ht)).2⟩
  obtain ⟨g,hg,he⟩ := extend_transport hW hb h0 hk
  exact ⟨g,hg,(hs.and he).mono fun _ h₁ h₂ => h₁.2 (h₁.1.mpr h₂)⟩

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
