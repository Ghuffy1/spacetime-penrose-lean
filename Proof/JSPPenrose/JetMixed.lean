import JSPPenrose.JetSmooth

/-! Commuting translation parameters with the full first test jet. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.JetRegularity
open ContinuousLinearMap
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 256

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
local notation "D" => fderiv ℝ


variable {u : G × E → F}
def second (u : G × E → F) (p : G × E) := (D u p).comp (ContinuousLinearMap.inr ℝ G E)

lemma second_smooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (second u) :=
  (hu.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))).clm_comp contDiff_const

lemma second_eval (hu : ContDiff ℝ ∞ u) (g : G) (y : E) :
    D (fun z => u (g,z)) y = second u (g,y) :=
  ((hu.differentiable (by simp) (g,y)).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right g y)).fderiv

lemma first_eval (hu : ContDiff ℝ ∞ u) (g : G) (y : E) :
    D (fun z => u (z,y)) g = first u (g,y) :=
  ((hu.differentiable (by simp) (g,y)).hasFDerivAt.comp g
    (hasFDerivAt_prodMk_left g y)).fderiv

def valueJet (u : G × E → F) (p : G × E) := (u p, second u p)

lemma valueJet_smooth (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (valueJet u) := hu.prodMk (second_smooth hu)

def parameter (u : G × E → F) (g v : G) (y : E) := first u (g,y) v

lemma parameter_smooth_test (hu : ContDiff ℝ ∞ u) (g v : G) :
    ContDiff ℝ ∞ (parameter u g v) :=
  ((first_smooth hu).comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const

lemma mixed (hu : ContDiff ℝ ∞ u) (g v : G) (y : E) :
    first (valueJet u) (g,y) v = (parameter u g v y,D (parameter u g v) y) := by
  have hd := hu.fderiv_right (by simp : (∞:ℕ∞ω) + 1 ≤ (∞:ℕ∞ω))
  have h₂ := hd.differentiable (by simp) (g,y)
  have hs := (second_smooth hu).differentiable (by simp) (g,y)
  have hp := (h₂.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) g y)).clm_apply
    (hasFDerivAt_const (v,(0:E)) y)
  have he : D (parameter u g v) y =
      (D u (g,y)).comp 0 + ((D (D u) (g,y)).comp (inr ℝ G E)).flip (v,0) :=
    hp.fderiv
  unfold first valueJet
  rw [DifferentiableAt.fderiv_prodMk (hu.differentiable (by simp) (g,y)) hs,he]
  apply Prod.ext
  · rfl
  · ext w
    change D (second u) (g,y) (v,0) w = _
    unfold second
    rw [fderiv_clm_comp h₂ (differentiableAt_const _)]
    simpa using (hu.contDiffAt (x := (g,y))).isSymmSndFDerivAt (by simp) (v,0) (0,w)

end Robinson.JetRegularity

end JSPPenrose.FixedProfileJet.ExhaustionData
