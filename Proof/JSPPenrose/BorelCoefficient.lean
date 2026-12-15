import JSPPenrose.BorelMonomial

/-! Turning the prescribed jet on the plane into a compactly supported smooth coefficient. -/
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


lemma jet_off (he : f =ᶠ[𝓝 x] fun _ => 0) (n : ℕ) :
    jet A f n =ᶠ[𝓝 x] fun _ => 0 := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [jet_succ]
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    have hz : jet A f n =ᶠ[𝓝 y] fun _ => 0 := hy
    rw [normal,hz.fderivWithin_eq_of_nhds,fderivWithin_const_apply,zero_apply]

lemma projected_smooth (hf : ContDiffOn ℝ ∞ f (half A)) (n : ℕ) :
    ContDiff ℝ ∞ (jet A f n ∘ proj A) :=
  contDiffOn_univ.mp ((jet_smooth A hf n).comp (proj A).contDiff.contDiffOn
    (fun _ _ => proj_mem A _))

lemma proj_line (hx : A.t x = 0) (t : ℝ) :
    proj A (x + t • A.e) = x := by simp [proj_eq,hx,A.unit]

variable [FiniteDimensional ℝ E] [HasContDiffBump E]

lemma summand (hf : ContDiffOn ℝ ∞ f (half A)) (hc : HasCompactSupport f) (n : ℕ) :
    ∃ u : E → F, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ Monomial A n u (jet A f n) := by
  obtain ⟨r,hr,hr'⟩ := hc.isBounded.subset_ball_lt 0 0
  let χ : ContDiffBump (0:E) := ⟨r,r+1,hr,by linarith⟩
  let z (y : E) := A.t y ^ n • ((n.factorial : ℝ)⁻¹ • jet A f n (proj A y))
  have hz : ContDiff ℝ ∞ z := (A.t.contDiff.pow n).smul
    ((projected_smooth A hf n).const_smul _)
  refine ⟨(χ : E → ℝ) • z,χ.contDiff.smul hz,χ.hasCompactSupport.smul_right,?_⟩
  intro x hx
  have he (t : ℝ) : z (x + t • A.e) = t ^ n • ((n.factorial : ℝ)⁻¹ • jet A f n x) := by
    simp [z,proj_line A hx,hx,A.unit]
  by_cases h : x ∈ tsupport f
  · have ht : Tendsto (fun t : ℝ => x + t • A.e) (𝓝 0) (𝓝 x) := by
      have hl : Continuous (fun t : ℝ => x + t • A.e) := by fun_prop
      simpa using hl.tendsto 0
    filter_upwards [ht.eventually (χ.eventuallyEq_one_of_mem_ball (hr' h))] with t hh
    change χ _ • z (x + t • A.e) = _
    rw [hh,Pi.one_apply,one_smul,he]
  have hi := (jet_off A (f := f) (notMem_tsupport_iff_eventuallyEq.mp h) n).self_of_nhds
  filter_upwards with t
  change χ _ • z (x + t • A.e) = _
  rw [he,hi,smul_zero,smul_zero,smul_zero]

end Robinson.SmoothFlow.Face.Jets
end JSPPenrose.FixedProfileJet.ExhaustionData
