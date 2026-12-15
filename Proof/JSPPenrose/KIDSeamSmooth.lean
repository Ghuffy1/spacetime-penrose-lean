import JSPPenrose.KIDSeamCoefficients

/-! Smooth coefficients of the intrinsic drift equation on all horizon components. -/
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

omit [T2Space M] in
include L in
lemma drift_regular : FaceTest.Regular (drift ν σ) := by
  intro p
  exact (Twist.sign_regular L.locally p).smul_section (ν.mixedTensorVector_smooth p)

variable [CompactSpace S]

include L in
lemma smooth (e : AsymptoticEnd M) : S∞ (zeroth ν σ) := by
  let : SigmaCompactSpace M := e.sigmaCompactSpace
  obtain ⟨N,hN,_,hE⟩ := Y.exists_compact_smooth_ambient_extension ν.value ν.value_smooth
  intro p
  apply (potential_reg d Y hN (Patch.sign (σ p)) p).congr_of_eventuallyEq
  filter_upwards [L.locally p] with q hq
  rw [zeroth,hq,hE q,ν.meanCurvature_eq_of_extension q N
    ((hN _).mdifferentiableAt (by simp)) (Eventually.of_forall hE)]

def coefficient (ν : Y.UnitNormalField d) (σ : S → Bool) (p : S) :=
  zeroth ν σ p - Y.surfaceDivergence d (-drift ν σ) p +
    Y.inducedMetric d p ((-drift ν σ) p) ((-drift ν σ) p)

include L in
lemma coefficient_regular (e : AsymptoticEnd M) : S∞ (coefficient ν σ) := by
  have hv := drift_regular L
  unfold FaceTest.Regular at hv
  have hw := hv.neg_section
  exact ((smooth L e).sub (fun p => Y.surfaceDivergence_smoothAt d (hw p))).add
    (fun p => Y.contMDiffAt_inducedMetric_apply d (hw p) (hw p))

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
