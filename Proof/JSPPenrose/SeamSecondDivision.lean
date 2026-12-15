import JSPPenrose.SeamDivision

/-! Second order division, sign and transversality at a face. -/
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

namespace Face
variable (A : Face E) {f : E → F}

lemma zero_deriv_at {g : E → F} (hg : ContDiff ℝ ∞ g)
    (he : ∀ᶠ y in 𝓝 x, f y = A.t y • g y) (hx : A.t x = 0) :
    fderiv ℝ f x A.e = g x := by
  have ht : f =ᶠ[𝓝 x] (fun y => A.t y • g y) := he
  rw [ht.fderiv_eq,fderiv_fun_smul A.t.differentiableAt (hg.differentiable (by simp) x)]
  simp [hx,A.unit]

variable [HasContDiffBump E]

lemma second [CompleteSpace F] (hx : A.t x = 0) (hf : SmoothNear f x)
    (hz : ∀ᶠ y in 𝓝 x, A.t y = 0 → f y = 0 ∧ fderiv ℝ f y A.e = 0) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, f y = (A.t y)^2 • g y := by
  obtain ⟨a,ha,h₁⟩ := A.divide hx hf (hz.mono fun _ hy he => (hy he).1)
  have h0 : ∀ᶠ y in 𝓝 x, A.t y = 0 → a y = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h₁,hz]
      with y hy hzy
    intro he
    exact (A.zero_deriv_at ha hy he).symm.trans (hzy he).2
  obtain ⟨b,hb,h₂⟩ := A.divide hx (f := a) (Eventually.of_forall fun _ => ha.contDiffAt) h0
  refine ⟨b,hb,?_⟩
  filter_upwards [h₁,h₂] with y hy hy'
  rw [hy,hy',smul_smul,sq]

lemma signs {T : E → ℝ} (hx : A.t x = 0) (hT : SmoothNear T x)
    (hz : ∀ᶠ y in 𝓝 x, A.t y = 0 → T y = 0) (hp : 0 < fderiv ℝ T x A.e) :
    ∀ᶠ y in 𝓝 x, 0 < T y ↔ 0 < A.t y := by
  obtain ⟨a,ha,h0,he⟩ := A.simple hx hT hz
  filter_upwards [he,ha.continuous.continuousAt.eventually (lt_mem_nhds
    (show 0 < a x by rw [h0]; exact hp))] with y hy h
  rw [hy,mul_pos_iff_of_pos_right h]

omit [HasContDiffBump E] in
lemma approach (hx : A.t x = 0) : ∃ᶠ y in 𝓝 x, 0 < A.t y := by
  have hu : Tendsto (fun r : ℝ => x + r • A.e) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun r : ℝ => x + r • A.e) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  by_contra! hn
  obtain ⟨r,hr,hle⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (hu.eventually hn)).exists
  simp [hx,A.unit,hr.not_ge] at hle

end Face
end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
