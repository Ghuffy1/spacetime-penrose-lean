import JSPPenrose.EndPhysicalLaw
import JSPPenrose.TwistEquations

/-! The pairing with the normal is smooth. Attaining the signed normal bound fixes every component of a causal shift. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

open EmbeddedSurface
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {T : Type*} [TopologicalSpace T] [ChartedSpace SurfacePoint T] [IsManifold (𝓡 2) ∞ T]
  {Y : EmbeddedSurface X T} {p : T}
  {n : ∀ p, SpatialTangent (Y.map p)} {σ : T → Bool} {m : ℝ}
  {f : X → ℝ}

open SchwarzschildGraph

variable {ν : Y.UnitNormalField d} {a : T → ℝ} {Z : SurfaceVectorField T}
    {η : (T → ℝ) → ℝ}


def normalValue (ν : Y.UnitNormalField d) (V : SpatialVectorField X) (p : T) :=
  d.metric.inner (Y.map p) (V (Y.map p)) (ν.value p)

lemma normal_regular (ν : Y.UnitNormalField d) (hv : Regular V) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (normalValue ν V) := by
  intro p
  have h : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (pair d V (ν.extension p)) (Y.map p) :=
    tensorEvaluation_smoothAt d.metric.contMDiff.contMDiffAt (hv _) (ν.extension_smooth p)
  refine (h.comp p (Y.smoothEmbedding.contMDiff p)).congr_of_eventuallyEq ?_
  filter_upwards [ν.extension_agrees p] with q hq
  simp only [normalValue,Function.comp_apply,pair,hq]

omit [IsManifold (𝓡 2) ∞ T] in
lemma sign_regular (hσ : ∀ p, ∀ᶠ q in 𝓝 p, σ q = σ p) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p => Patch.sign (σ p)) := by
  intro p
  refine (contMDiffAt_const (c := Patch.sign (σ p))).congr_of_eventuallyEq ?_
  filter_upwards [hσ p] with q hq using congrArg Patch.sign hq

lemma causal_equality (hs : 0 ≤ R.N (Y.map p))
    (he : normalValue ν R.Y p = Patch.sign (σ p) * R.u (Y.map p)) :
    R.Y (Y.map p) = (Patch.sign (σ p) * R.u (Y.map p)) • ν.value p := by
  apply sub_eq_zero.mp
  by_contra hn
  have hp := d.metric.pos _ _ hn
  have h := (ν.isUnitNormal p).1
  unfold normalValue at he
  simp only [map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,h,
    d.metric.symm _ (ν.value p) (R.Y (Y.map p)),he] at hp
  unfold Potentials.N at hs
  cases hσ : σ p <;> simp only [hσ,Patch.sign,Bool.false_eq_true,ite_false,ite_true] at hp <;>
    linarith only [hp,hs]

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
