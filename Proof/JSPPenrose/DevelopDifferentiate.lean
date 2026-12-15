import JSPPenrose.DevelopJet

/-! Differentiation of a family of exact metric pullbacks in coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Develop

open ContinuousLinearMap
open scoped Instances
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {G B : E → Form E} {f : E → E} {y : E}

def Preserves (G B : Form E) (A : Lin E) := ∀ v w, G v w = B (A v) (A w)

theorem differentiate [FiniteDimensional ℝ E]
    (hi : (G y).IsInvertible) (hs : ∀ u v, B y u v = B y v u)
    (hg : DifferentiableAt ℝ G y) (hb : DifferentiableAt ℝ B y)
    (hf : ContDiffAt ℝ ∞ f y)
    (he : ∀ᶠ x in 𝓝 y, Preserves (G x) (B x) (fderiv ℝ f x)) :
    fderiv ℝ (fderiv ℝ f) y =
      recover (G y) (fderiv ℝ G y) (fderiv ℝ B y) (fderiv ℝ f y) := by
  apply recover_eq _ (B y) _ _ _ _ hi hs he.self_of_nhds
  · exact hf.isSymmSndFDerivAt (by simp [minSmoothness]; infer_instance)
  intro u v w
  have ha := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hl := (hg.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).clm_apply
    (hasFDerivAt_const w y)
  have hv := ha.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  have hw := ha.hasFDerivAt.clm_apply (hasFDerivAt_const w y)
  have hr := (hb.hasFDerivAt.clm_apply hv).clm_apply hw
  have heq := hl.unique (hr.congr_of_eventuallyEq (he.mono fun _ h => h v w))
  have hh := congrArg (fun d : E →L[ℝ] ℝ => d u) heq
  simp only [add_apply,comp_apply,zero_apply,map_zero,flip_apply,zero_add] at hh
  rw [hh]
  ring

end Robinson.Develop

end JSPPenrose.FixedProfileJet.ExhaustionData
