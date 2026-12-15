import JSPPenrose.KIDSeamShift

/-! The mixed shift derivative determines the normal curvature contraction in the second stationary equation. -/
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

omit [T2Space M]

include H in
lemma normal_metric : 𝑔 (𝑫 𝑛) 𝑛 = -(𝑢 * 𝑘 𝑛 𝑛) := by
  have h := H.first 𝑦 𝑛 𝑛
  rw [d.metric.symm _ 𝑛 (𝑫 𝑛)] at h
  linarith only [h]

include H L in
lemma mixed_metric : 𝑔 (𝑫 𝑛) 𝑣 = -(2 * 𝑢 * 𝑘 𝑛 𝑣) - 𝑠 * δ R.u 𝑦 𝑣 := by
  have h := H.first 𝑦 𝑛 𝑣
  rw [normal_differential L] at h
  linarith only [h]

include H L in
lemma normal_tensor :
    𝑘 (𝑫 𝑛) 𝑛 = -(2 * 𝑢 * 𝑘 𝑛 (shape d 𝑦 𝑛)) + 𝑢 * (𝑘 𝑛 𝑛)^2 - 𝑠 * δ R.u 𝑦 𝑣 := by
  have h := mixed_metric H L (p:=p)
  conv_lhs at h => rw [decompose,map_sub,map_smul,smul_eq_mul,normal_metric H,
    d.metric.symm _ (𝑫 𝑛) (shape d 𝑦 𝑛),shape_pair,d.tensor_symmetric _ 𝑛 (𝑫 𝑛)]
  have he : 𝑘 𝑛 𝑣 = 𝑘 𝑛 (shape d 𝑦 𝑛) - (𝑘 𝑛 𝑛)^2 := by
    rw [decompose,map_sub,map_smul,smul_eq_mul,sq]
  rw [he] at h
  linarith only [h]

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
