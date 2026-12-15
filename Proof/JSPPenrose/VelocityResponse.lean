import JSPPenrose.VelocityCovector
import JSPPenrose.VelocityEnergy

/-! The Hamiltonian and momentum variations give exactly the required active response. -/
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

include G₁

lemma TensorJet.spatial (ht : Diverges d A T) (E : Frame d x B) (h : Flat d x V)
    (hf : Jet (fun t y => (D t).momentumCovector y (V y)) f) :
    f x = Dust.spatial d A T trA 𝑠 B x V (applyField L V) := by
  obtain ⟨b,hb,he⟩ := G₁.momentum_exists h.reg
  rw [hf.unique hb,he x h,G₁.shape_div ht E h,Dust.spatial]
  have hm := mixed_derivative G₁.metric.smooth G₁.metric.symmetric E V
  linarith only [hm]

lemma TensorJet.first (ht : Diverges d A T) (hr : Regular T) :
    ∃ p : Form X, First d D A (Dust.hamiltonian d A L T) p ∧
      ∀ {n : ℕ} {x : X} {B : Fin n → SpatialVectorField X},
        Frame d x B → ∀ V, Flat d x V →
          Feasible.read d A (Dust.hamiltonian d A L T) p x (V x) =
            Dust.response d A L T B x V := by
  obtain ⟨p,hp⟩ := G₁.momentum
  refine ⟨p,⟨G₁.metric.zero,?_,(G₁.energy ht hr).rate,?_⟩,?_⟩
  · intro y V W hv hw
    exact (G₁.metric.change _ _ hv hw).rate y
  · exact fun y V hv => (hp V hv).rate y
  intro n y B E V h
  have he := G₁.spatial ht E h (hp V h.reg)
  rw [Feasible.read,Dust.response,← he]

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
