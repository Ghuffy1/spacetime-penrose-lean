import JSPPenrose.KruskalVelocity

/-! Evaluation of the null metric on arbitrary coordinate tangents. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Kruskal
open SchwarzschildGraph
open scoped RealInnerProductSpace
set_option maxHeartbeats 2400000
variable {m l t : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {L T : E → ℝ} {A : E → SpatialPoint} {U : E → Space}

lemma line_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (h : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have he : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hf : DifferentiableAt ℝ f (x + (0:ℝ) • v) := by simpa using h
  simpa [Function.comp_def] using hf.hasFDerivAt.comp_hasDerivAt 0 he

theorem square_curve (hm : 0 < m) (hl : 0 < L x) (hs : L x ^ 2 < 1)
    (hL : DifferentiableAt ℝ L x) (hT : DifferentiableAt ℝ T x)
    (hA : DifferentiableAt ℝ A x) (hU : DifferentiableAt ℝ U x)
    (he : U =ᶠ[𝓝 x] fun z => event m (L z) (T z) (A z)) (v : E) :
    square m (L x ^ 2) (fderiv ℝ U x v) =
      16*m^2/(1-L x^2)^4 * (fderiv ℝ L x v)^2 -
      L x^2 * (fderiv ℝ T x v)^2 + radiusOfNorm m (L x ^ 2)^2 * ‖fderiv ℝ A x v‖^2 := by
  have hh := rate_deriv m (L := fun r => L (x + r • v)) (s := 0) (by simpa using hl)
    (by simpa using hs) (line_deriv hL v) (line_deriv hT v) (line_deriv hA v)
  have ht : Tendsto (fun r : ℝ => x + r • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun r : ℝ => x + r • v) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto
  have hu := (line_deriv hU v).unique (hh.congr_of_eventuallyEq (ht.eventually he))
  simp only [zero_smul,add_zero] at hu
  rw [hu,square_rate hm hl hs]

end Robinson.Kruskal

end JSPPenrose.FixedProfileJet.ExhaustionData
