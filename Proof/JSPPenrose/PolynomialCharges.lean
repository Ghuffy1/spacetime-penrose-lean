import JSPPenrose.PolynomialSupport
import JSPPenrose.CompactModifiedEnd
import JSPPenrose.CompactModificationIntegrability
import JSPPenrose.CompactMetricComparison
import JSPPenrose.FeasiblePaths

/-! Compact variations preserve completeness, decay, integrated constraints, ADM charges and boundary values. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments
open Separation SmoothInitialData SmoothFlow FiberBundle Module Twist

variable {X : Type*} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {R : Potentials d}
  {x y : X} {V W : SpatialVectorField X} {f g w : X → ℝ}
attribute [local instance] Separation.cutMeasurable Separation.cutBorel
local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {e : AsymptoticEnd X} {M : Separation.State (Slots d)}
open Normalization

namespace Velocity
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 110000

open Feasible Parallel ContinuousLinearMap
variable {n : ℕ} {F G : ℝ → X → ℝ} {a b c : X → ℝ}
local notation "SD" => ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

local notation "J" => SpatialIndex
local notation "𝑔" => d.metric.inner
variable {o : X} {P : Local.Window o} {D : ℝ → SmoothInitialData X} {A : Operator X}
  {Y Z : ℝ → SpatialVectorField X} {U : SpatialVectorField X}

local notation "∇" => d.covariantDerivative
local notation "Lb" => VectorField.mlieBracket (𝓡∂ 3)
variable (H : MetricJet d D A)

local notation "C" => gamma D
local notation "P₁" => dop d A

variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}
  {L : Operator X} {T : SpatialVectorField X}
local notation "trA" => Dust.trace A

variable {M₁ : ℝ → Operator X} {r : SpatialVectorField X → SpatialVectorField X}

local notation "S" => shape d
local notation "K" => d.secondFundamentalForm
local notation "τ" => tau d
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "𝒟" => d.secondFundamentalDerivative
local notation "𝑡" => Dust.trace L

local notation "𝑅" => shapeRate d A L
local notation "𝑠" => Dust.traceShape d A
variable (G₁ : TensorJet d D A L)

namespace Polynomial

open RestCorrection AsymptoticEnd
variable {s : ℝ} (h : Fields d A L) {R₁ : Set X}

open SchwarzschildGraph
variable [ConnectedSpace X] (k : Dust.CompactTest d A L T)
  {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}
  {β : Boost} {I P₀ : Type*} [TopologicalSpace P₀] [CompactSpace P₀]
  {η : I → ℝ} {Y₀ : P₀ → BoundaryPoint X}
  {σ : ConnectedComponents (BoundaryPoint X) → HorizonSign}

lemma admissible (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hb : e.compactSet.Nonempty) (hq : ‖q.momentum‖ < q.energy) (β : Boost) (s : ℝ) :
    let F := data (fields k) s
    F.IsComplete ∧ e.HasRequiredDecay F ∧ F.HasIntegrableConstraints ∧
      ∃ q' : ADMCharges (e.metricInCoordinates F) (e.tensorInCoordinates F),
        ‖q'.momentum‖ < q'.energy ∧ supportEnergy β q' = supportEnergy β q + s*0 := by
  let F := data (fields k) s
  obtain ⟨R,hR,_,h0⟩ := k.support
  have hg (y : X) (hy : y ∉ R) : F.metric.inner y = d.metric.inner y :=
    fixed_metric (fields k) s (h0 y hy).1
  have hk (y : X) (hy : y ∉ R) : F.secondFundamentalForm y = K y :=
    fixed_tensor (fields k) s (h0 y hy).2.1
  refine ⟨isComplete_of_eq_off_compact d F hR (fun y hy => (hg y hy).symm) hc,
    e.hasRequiredDecay_of_eq_off_compact d F hd hR hg hk,
    e.hasIntegrableConstraints_of_eq_off_compact d F hd hb hi hR hg hk,
    e.chargesOfEqOffCompact d F hd hR hg hk q,hq,?_⟩
  rw [mul_zero,add_zero]
  rfl

omit [ConnectedSpace X] [CompactSpace P₀] in
lemma face (hy : Function.Surjective Y₀)
    (hz : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0) :
    FaceChange (data (fields k)) Y₀ σ 0 := by
  have he : faceScore (data (fields k)) Y₀ σ = fun _ _ => 0 := by
    funext t p
    rw [faceScore,boundary k,hz,neg_zero]
  refine ⟨hy,?_,?_⟩
  · rw [he]
    exact fun _ => rfl
  rw [he]
  exact fun _ => Change.const 0

end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
