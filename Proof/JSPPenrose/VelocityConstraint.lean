import JSPPenrose.VelocityResponse
import JSPPenrose.DustSlice

/-! The active constraint derivative for a family prescribed at the level of the metric and covariant tensor. -/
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

def scoreVariation (d : SmoothInitialData X) (A : Operator X) (w a : X → ℝ)
    (p : Form X) (b : ℝ) : Slots d → ℝ
  | none => b
  | some z => Feasible.read d A a p z.base z.v / w z.base

include G₁ in
theorem TensorJet.constraint (ht : Diverges d A T) (hr : Regular T)
    (hd : d.SatisfiesDominantEnergyCondition) (hw : ∀ x, 0 < w x) :
    ∃ a, Dust.Matches d w A L T a ∧ ConstraintChange D w a := by
  obtain ⟨p,hp,h⟩ := G₁.first ht hr
  refine ⟨scoreVariation d A w (Dust.hamiltonian d A L T) p 0,⟨rfl,?_⟩,?_⟩
  · intro z n B E V hv he
    rw [scoreVariation,← h E V hv,he]
  apply hp.constraint hd
  intro z
  rw [scoreVariation,mul_comm,div_mul_cancel₀ _ (hw _).ne']

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
