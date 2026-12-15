import JSPPenrose.KIDSeamSmooth

/-! The boundary lapse satisfies the required adjoint tests whenever the outward mean curvature is nonnegative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.KIDSeam
open SmoothFlow Twist Moments RestCorrection EmbeddedSurface SmoothInitialData FiberBundle
open scoped RealInnerProductSpace
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 120000

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M} {x : M} {f : M → ℝ}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

open SchwarzschildGraph ContinuousLinearMap
variable {Y : EmbeddedSurface M S} {d : SmoothInitialData M} {ν : Y.UnitNormalField d}
  {p : S} {R : Potentials d} {σ : S → Bool} {m : ℝ}
  (H : Equations R) (L : Patch.SignedSurface Y R ν.value σ m)
local notation "𝑦" => Y.map p
local notation "𝑛" => ν.value p
local notation "𝑠" => Patch.sign (σ p)
local notation "𝑔" => d.metric.inner (Y.map p)
local notation "𝑘" => d.secondFundamentalForm (Y.map p)
local notation "𝑫" => d.connection R.Y (Y.map p)
local notation "𝑢" => R.u (Y.map p)
local notation "𝑉" => ν.mixedTensorVector p
local notation "𝑣" => Y.differential p (ν.mixedTensorVector p)
local notation "𝒟" => mvfderiv (I := 𝓡 2)
local notation "𝑈" => R.u ∘ Y.map
local notation "S∞" => ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞

include H L in
lemma drift_equation :
    Y.surfaceDriftOperator d (coefficient ν σ) (-drift ν σ) 𝑈 p =
      ν.meanCurvature p * kappa m := by
  unfold surfaceDriftOperator
  rw [Y.inducedMetric_symmetric d p,Y.surfaceGradient_pairing,restricted H L]
  simp only [Pi.neg_apply,map_neg,coefficient,Function.comp_apply]
  ring

variable [T2Space S] [CompactSpace S]
attribute [local instance] Separation.cutMeasurable Separation.cutBorel

include H L in
theorem tests (e : AsymptoticEnd M) (hm : 0 < m) (hn : ∀ y, 0 ≤ R.u y)
    (hH : ∀ p, 0 ≤ ν.meanCurvature p) :
    ∃ b, FaceTest.Tests Y d 𝑈 (coefficient ν σ) (drift ν σ) b := by
  have hu : S∞ 𝑈 := R.lapse.comp Y.smoothEmbedding.contMDiff
  have hv := drift_regular L
  unfold FaceTest.Regular at hv
  have ha := coefficient_regular L e
  refine ⟨Y.surfaceDriftOperator d (coefficient ν σ) (-drift ν σ) 𝑈,hu,hv,ha,
    FaceTest.drift_smooth Y d ha hv.neg_section hu,fun q => hn _,?_,?_⟩
  · intro q
    rw [drift_equation H L]
    exact mul_nonneg (hH q) (by unfold kappa; positivity)
  intro f hf
  exact Y.integral_surfaceDriftOperator_adjoint d _ _ _ _ ha.continuous hv hu hf

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
