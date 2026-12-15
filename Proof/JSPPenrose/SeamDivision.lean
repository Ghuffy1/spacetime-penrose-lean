import JSPPenrose.SeamDifference

/-! Smooth division by a boundary coordinate, and by any defining function with simple zero. -/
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

structure Face (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  t : E →L[ℝ] ℝ
  e : E
  unit : t e = 1

def SmoothNear (f : E → F) (x : E) := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

namespace Face

variable [HasContDiffBump E] [CompleteSpace F] (A : Face E) {f : E → F}

lemma divide (hx : A.t x = 0) (hf : SmoothNear f x)
    (hz : ∀ᶠ y in 𝓝 x, A.t y = 0 → f y = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, f y = A.t y • g y := by
  obtain ⟨G,hG,he⟩ := global_rep hf
  obtain ⟨g,hg,h⟩ := smooth_difference hG A.t A.e
  have ht : Tendsto (fun y => y - A.t y • A.e) (𝓝 x) (𝓝 x) := by
    simpa [hx] using (continuousAt_id (x := x)).tendsto.sub
      (A.t.continuous.continuousAt.tendsto.smul (tendsto_const_nhds (x := A.e)))
  refine ⟨g,hg,?_⟩
  filter_upwards [he,ht.eventually he,ht.eventually hz] with y hy he' hz'
  have hj := hz' (by simp [A.unit])
  simpa only [hy,he',hj,sub_zero] using h y

lemma simple {s : E → ℝ} (hx : A.t x = 0) (hs : SmoothNear s x)
    (hz : ∀ᶠ y in 𝓝 x, A.t y = 0 → s y = 0) :
    ∃ a : E → ℝ, ContDiff ℝ ∞ a ∧ a x = fderiv ℝ s x A.e ∧
      ∀ᶠ y in 𝓝 x, s y = A.t y * a y := by
  obtain ⟨a,ha,he⟩ := A.divide hx hs hz
  refine ⟨a,ha,?_,he⟩
  have h1 : s =ᶠ[𝓝 x] (⇑A.t * a) := he
  rw [h1.fderiv_eq,(A.t.hasFDerivAt.mul ((ha.differentiable (by simp) x).hasFDerivAt)).fderiv]
  simp [hx,A.unit]

lemma quotient {s : E → ℝ} (hx : A.t x = 0) (hs : SmoothNear s x)
    (hsz : ∀ᶠ y in 𝓝 x, A.t y = 0 → s y = 0) (hsp : fderiv ℝ s x A.e ≠ 0)
    (hf : SmoothNear f x) (hz : ∀ᶠ y in 𝓝 x, A.t y = 0 → f y = 0) :
    ∃ g : E → F, SmoothNear g x ∧ ∀ᶠ y in 𝓝 x, f y = s y • g y := by
  obtain ⟨a,ha,h0,h₁⟩ := A.simple hx hs hsz
  obtain ⟨b,hb,h₂⟩ := A.divide hx hf hz
  have hne := ha.continuous.continuousAt.eventually_ne (h0.symm ▸ hsp : a x ≠ 0)
  refine ⟨fun y => (a y)⁻¹ • b y, ?_,?_⟩
  · exact hne.mono fun y hy => (ha.contDiffAt.inv hy).smul hb.contDiffAt
  filter_upwards [hne,h₁,h₂] with y hy hy₁ hy₂
  rw [hy₁,hy₂,mul_smul,smul_inv_smul₀ hy]

end Face
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
