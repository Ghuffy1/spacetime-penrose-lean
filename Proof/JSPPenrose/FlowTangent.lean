import JSPPenrose.FlowChartMetric

/-! The variational equation of a jointly smooth local flow. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E → E} {Φ : E × ℝ → E} {x : E} {t : ℝ}

def spatial (Φ : E × ℝ → E) (x : E) (t : ℝ) (v : E) := fderiv ℝ Φ (x,t) (v,0)

lemma time_deriv (h : DifferentiableAt ℝ Φ (x,t)) :
    HasDerivAt (fun s => Φ (x,s)) (fderiv ℝ Φ (x,t) (0,1)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))

lemma space_deriv (h : DifferentiableAt ℝ Φ (x,t)) (v : E) :
    fderiv ℝ (fun y => Φ (y,t)) x v = spatial Φ x t v := by
  have he : HasFDerivAt (fun y => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x)
  exact DFunLike.congr_fun (h.hasFDerivAt.comp x he).fderiv v

lemma variation (h : ContDiffAt ℝ ∞ Φ (x,t))
    (hF : DifferentiableAt ℝ F (Φ (x,t)))
    (hv : ∀ᶠ z in 𝓝 (x,t), ContDiffAt ℝ ∞ Φ z ∧
      HasDerivAt (fun s => Φ (z.1,s)) (F (Φ z)) z.2) (v : E) :
    HasDerivAt (fun r => spatial Φ x r v)
      (fderiv ℝ F (Φ (x,t)) (spatial Φ x t v)) t := by
  have he : (fun z => fderiv ℝ Φ z (0,1)) =ᶠ[𝓝 (x,t)] F ∘ Φ := by
    filter_upwards [hv] with z hz
    exact (time_deriv (hz.1.differentiableAt (by simp))).unique hz.2
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ Φ) (x,t) := h.fderiv_right (by simp)
  have he' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_clm_apply (hd.differentiableAt (by simp)) (differentiableAt_const ((0:E),(1:ℝ))),
    fderiv_comp (x,t) hF (h.differentiableAt (by simp))] at he'
  have hu := DFunLike.congr_fun he' (v,0)
  simp at hu
  have hh := time_deriv ((hd.differentiableAt (by simp)).clm_apply
    (differentiableAt_const (v,(0:ℝ))))
  rw [fderiv_clm_apply (hd.differentiableAt (by simp)) (differentiableAt_const (v,(0:ℝ)))] at hh
  simp at hh
  rw [(h.isSymmSndFDerivAt (by simp)).eq (0,1) (v,0), hu] at hh
  exact hh

lemma initial_derivative (h : ContDiffAt ℝ ∞ Φ (x,0))
    (hi : ∀ᶠ y in 𝓝 x, Φ (y,0) = y) (v : E) :
    spatial Φ x 0 v = v := by
  have he : (fun y => Φ (y,0)) =ᶠ[𝓝 x] id := hi
  rw [← space_deriv (h.differentiableAt (by simp)),he.fderiv_eq,fderiv_id]
  rfl

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
