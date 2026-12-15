import JSPPenrose.KIDSeamLaplacian

/-! Tangential and normal derivatives of the signed shift and the mixed curvature projection. -/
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

include L in
lemma normal_differential (v : SurfaceTangent p) :
    𝑔 𝑛 (𝑫 (Y.differential p v)) = 𝑠 * δ R.u 𝑦 (Y.differential p v) := by
  have hf := (ν.extension_smooth p).mdifferentiableAt (by simp)
  have hy := (R.shift 𝑦).mdifferentiableAt (by simp)
  have hh := tensorEvaluation_mdifferentiableAt
    (d.metric.contMDiff.mdifferentiableAt (x:=𝑦) (by simp)) hy hf
  have he : ∀ᶠ q in 𝓝 p, d.metric.inner (Y.map q) (R.Y (Y.map q))
      (ν.extension p (Y.map q)) = (𝑠 • R.u) (Y.map q) := by
    filter_upwards [ν.extension_agrees p,L.locally p] with q hq hs
    rw [hq,L.shift,hs,map_smul,smul_apply,(ν.isUnitNormal q).1]
    simp
  have ha := Y.scalarDerivative_eq_of_eventuallyEq_on_surface p hh
    (((show C∞ (𝑠 • R.u) from (show C∞ (fun _ : M => 𝑠) from contMDiff_const).mul R.lapse) 𝑦).mdifferentiableAt (by simp)) he v
  rw [Velocity.Directions.diff_scale _ R.lapse] at ha
  have hm := d.connection_metricDerivative_zero (Y.differential p v) hy hf
  unfold SmoothInitialData.tensorDerivativeOnFields at hm
  rw [ha,ν.extension_value,d.metric.symm _ (𝑫 _),L.shift p,
    map_smul,smul_apply,ν.derivative_normal_orthogonal,smul_zero] at hm
  linarith only [hm]

include L in
lemma normal_lapse : δ R.u 𝑦 𝑛 = kappa m - 𝑠 * 𝑢 * 𝑘 𝑛 𝑛 := by
  have h := L.gravity p
  rw [Potentials.force,L.shift p,map_smul,smul_apply,smul_eq_mul] at h
  linarith only [h]


lemma tangential_projection (ν : Y.UnitNormalField d) (p : S) :
    ν.mixedTensorVector p = Y.tangentAdjoint d p (shape d (Y.map p) (ν.value p)) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric d).toRiemannianMetric⟩
  apply ext_inner_right ℝ
  intro v
  change Y.inducedMetric d p _ v = Y.inducedMetric d p _ v
  rw [ν.mixedTensorVector_pairing,Y.tangentAdjoint_pairing,shape_pair]

lemma decompose : 𝑣 = shape d 𝑦 𝑛 - (𝑘 𝑛 𝑛) • 𝑛 := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨d.metric.toRiemannianMetric⟩
  rw [tangential_projection]
  change ((Y.differential p).comp (Y.tangentAdjoint d p)) (shape d 𝑦 𝑛) = _
  rw [Y.differential_tangentAdjoint d p (ν.isUnitNormal p),MetricContraction.normalProjection_apply]
  rw [real_inner_comm]
  change _ - (𝑔 (shape d 𝑦 𝑛) 𝑛) • 𝑛 = _
  rw [shape_pair]

end Robinson.KIDSeam
end JSPPenrose.FixedProfileJet.ExhaustionData
