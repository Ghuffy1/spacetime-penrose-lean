import JSPPenrose.FacesCombined
import JSPPenrose.DirectionsSum

/-! The exact conformal velocity and signed boundary score over fixed initial data. -/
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

local notation "𝑗" => d.momentumCovector

namespace Directions
variable {A' L' : Operator X} {T' : SpatialVectorField X}
  {p p' : Slots d → ℝ} {c₁ : ℝ}

namespace Conformal

omit [T2Space X] in
lemma stationary (d : SmoothInitialData X) : TensorJet d (fun _ => d) 0 0 := by
  have h := zero d
  refine ⟨⟨rfl,h.metric_reg,h.metric_symm,?_⟩,h.tensor_reg,?_⟩
  · intro V W hv hw
    apply (Jet.fixed (pair_reg d hv hw)).congr rfl
    funext y
    simp
  intro V W hv hw
  apply (Jet.fixed (Polynomial.tensor_reg d hv hw)).congr rfl
  funext y
  simp [Dust.trace_zero]

theorem constraint (hf : C∞ f) (hb : Bdd f)
    (h : Relates d w (metric f) (stressField d f) (flux d f) p)
    (hw : ∀ x, 0 < w x) (hd : d.SatisfiesDominantEnergyCondition) :
    ConstraintChange (path (fun _ => d) hf) w p := by
  simpa only [zero_add] using combined hf hb (zero d) (stationary d) (empty d w) h hw hd

omit [T2Space X] in
lemma marginal (d : SmoothInitialData X)
    (σ : ConnectedComponents (BoundaryPoint X) → HorizonSign)
    (hz : ∀ p : BoundaryPoint X,
      d.boundaryUnitNormal.nullExpansion (σ (ConnectedComponents.mk p)) p = 0) :
    FaceChange (fun _ => d) id σ 0 := by
  have he : faceScore (fun _ => d) id σ = fun _ _ => 0 := by
    funext t p
    rw [faceScore,hz,neg_zero]
  refine ⟨Function.surjective_id,?_,?_⟩
  · rw [he]
    exact fun _ => rfl
  rw [he]
  exact fun _ => Change.const 0

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
