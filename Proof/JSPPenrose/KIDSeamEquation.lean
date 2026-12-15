import JSPPenrose.KIDSeamTensor

/-! Stationarity and the signed horizon laws give an intrinsic equation for the boundary lapse. -/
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

def normal_part (d : SmoothInitialData M) (x : M) (n : SpatialTangent x) (s : ℝ) :=
  d.ricciValue x n n + tau d x * d.secondFundamentalForm x n n +
  2 * d.secondFundamentalForm x n (shape d x n) - 2 * (d.secondFundamentalForm x n n)^2 +
  s * d.momentumCovector x n - s * d.secondFundamentalDerivative x n n n

omit [T2Space M] in
include H L in
lemma normal_hessian :
    d.hessianTensor R.u 𝑦 𝑛 𝑛 =
      𝑢 * normal_part d 𝑦 𝑛 𝑠 + 2 * 𝑠 * δ R.u 𝑦 𝑣 := by
  have h := H.second 𝑦 𝑛 𝑛
  rw [L.shift p,d.secondFundamentalDerivative_smul_direction,map_smul,
    d.tensor_symmetric _ 𝑛 (𝑫 𝑛),d.tensor_symmetric _ (shape d 𝑦 𝑛) 𝑛,
    normal_tensor H L] at h
  simp only [smul_apply,smul_eq_mul,(ν.isUnitNormal p).1] at h
  unfold normal_part
  linear_combination h

def potential (d : SmoothInitialData M) (x : M) (n : SpatialTangent x) (s h : ℝ) :=
  (d.intrinsicEnergyDensity x + d.intrinsicTensorNormSq d.secondFundamentalForm x -
    s * δ (tau d) x n) - normal_part d x n s + h * s * d.secondFundamentalForm x n n

def drift (ν : Y.UnitNormalField d) (σ : S → Bool) : SurfaceVectorField S :=
  fun p => Patch.sign (σ p) • ν.mixedTensorVector p

def zeroth (ν : Y.UnitNormalField d) (σ : S → Bool) (p : S) :=
  potential d (Y.map p) (ν.value p) (Patch.sign (σ p)) (ν.meanCurvature p)

include H L in
lemma restricted :
    Y.surfaceLaplacian d 𝑈 p =
      zeroth ν σ p * 𝑢 - 2 * 𝒟 𝑈 p (drift ν σ p) - ν.meanCurvature p * kappa m := by
  have h := H.scalar 𝑦
  rw [L.shift p,map_smul,smul_eq_mul] at h
  have hd : 𝒟 𝑈 p 𝑉 = δ R.u 𝑦 𝑣 :=
    mvfderiv_comp_apply p ((R.lapse _).mdifferentiableAt (by simp))
      (Y.smoothEmbedding.contMDiff.mdifferentiableAt (by simp)) _
  rw [laplace_restriction ν R.u (R.lapse _),normal_hessian H L,normal_lapse L,
    drift,map_smul,smul_eq_mul,hd]
  unfold zeroth potential
  linear_combination h

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
