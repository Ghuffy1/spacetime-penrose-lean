import JSPPenrose.ResponseMorrey

/-! Local source estimates pass to odd reflection and to normalization of the equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace JSPPenrose.FixedProfileJet.PreparedHolderProblem
open Bundle Set Filter MeasureTheory Manifold Metric OuterAtlas ManifoldMixedGraph IntrinsicH1
open ChartComparison ProfileHomotopy EllipticPdes.Sobolev
open scoped Topology Manifold ContDiff RealInnerProductSpace NNReal ENNReal
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
local instance LocalMassReflectionMeas : MeasurableSpace M := borel M
local instance LocalMassReflectionBorel : BorelSpace M := ⟨rfl⟩
variable (A : PreparedHolderProblem data)

open NeumannReflection
namespace LocalMassControl

variable {g : SpatialPoint → ℝ} {W R : ℝ}

theorem integral_bound (h : LocalMassControl g R W) (hw : 0 ≤ W)
    (c : SpatialPoint) {r : ℝ} (hr : 0 < r) (hs : r ≤ R) :
    (∫ x in closedBall c r, |g x|) ≤ W * r^(1+(3/2:ℝ)) := by
  have e := h.growth c r hr hs
  rw [withDensity_apply _ isClosed_closedBall.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal h.integrable.abs.integrableOn
      (Eventually.of_forall fun _ => abs_nonneg _)] at e
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp e

theorem scale (h : LocalMassControl g R W) (hw : 0 ≤ W) {t : ℝ} (ht : |t| ≤ 1) :
    LocalMassControl (fun x => t * g x) R W := by
  refine ⟨measurable_const.mul h.measurable,h.integrable.const_mul t,?_⟩
  intro c r hr hs
  rw [withDensity_apply _ isClosed_closedBall.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal (h.integrable.const_mul t).abs.integrableOn
      (Eventually.of_forall fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (h.integral_bound hw c hr hs)
  apply integral_mono (h.integrable.const_mul t).abs.integrableOn h.integrable.abs.integrableOn
  intro x
  simp only [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) ht

theorem odd (h : LocalMassControl g R W) (hw : 0 ≤ W)
    (n : SpatialIndex) (off : ∀ x, x n ≤ 0 → g x = 0) :
    LocalMassControl (signedExtension n (-1) g) R (2*W) := by
  let J := reflection n
  have eq : signedExtension n (-1) g = fun x => g x - g (J x) := by
    funext x
    by_cases hx : 0 ≤ x n
    · rw [signedExtension_of_nonneg _ _ _ hx,off (J x),sub_zero]
      simpa only [J,reflection_apply_normal,neg_nonpos] using hx
    · rw [signedExtension_of_neg _ _ _ (lt_of_not_ge hx),off x (le_of_not_ge hx),zero_sub,neg_one_mul]
  rw [eq]
  have hg : Integrable (fun x => g (J x)) volume :=
    J.measurePreserving.integrable_comp_of_integrable h.integrable
  have diff : Integrable (fun x => g x - g (J x)) volume := h.integrable.sub hg
  have sum : Integrable (fun x => |g x| + |g (J x)|) volume := h.integrable.abs.add hg.abs
  refine ⟨h.measurable.sub (h.measurable.comp J.continuous.measurable),h.integrable.sub hg,?_⟩
  intro c r hr hs
  rw [withDensity_apply _ isClosed_closedBall.measurableSet,
    ← ofReal_integral_eq_lintegral_ofReal diff.abs.integrableOn
      (Eventually.of_forall fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have step : (∫ x in closedBall c r, |g x - g (J x)|) ≤
      ∫ x in closedBall c r, |g x| + |g (J x)| :=
    integral_mono diff.abs.integrableOn sum.integrableOn
      (fun _ => abs_sub _ _)
  rw [integral_add h.integrable.abs.integrableOn hg.abs.integrableOn] at step
  have pre : J ⁻¹' closedBall (J c) r = closedBall c r := by
    ext x
    simp only [mem_preimage,mem_closedBall,J.isometry.dist_eq]
  have cv := J.measurePreserving.setIntegral_preimage_emb J.toHomeomorph.measurableEmbedding
    (fun x => |g x|) (closedBall (J c) r)
  rw [pre] at cv
  exact step.trans ((add_le_add (h.integral_bound hw c hr hs)
    (cv.le.trans (h.integral_bound hw (J c) hr hs))).trans_eq (by ring))

end LocalMassControl

end JSPPenrose.FixedProfileJet.PreparedHolderProblem
