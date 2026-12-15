import JSPPenrose.VelocityMomentum

/-! The velocity of a family of covectors is itself an intrinsic covector. -/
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

lemma form_exists (q : ℝ → Form X) (h : ∀ V : SpatialVectorField X, Regular V →
    ∃ a, Jet (fun t y => q t y (V y)) a) :
    ∃ p : Form X, ∀ V : SpatialVectorField X, Regular V →
      Jet (fun t y => q t y (V y)) (fun y => p y (V y)) := by
  let P := fun x : X => chosenWindow x
  choose a ha using fun (x : X) i => h _ ((P x).field_reg i)
  refine ⟨fun x => ∑ i, a x i x • δ ((P x).slot i) x,?_⟩
  intro V hv
  obtain ⟨b,hb⟩ := h V hv
  apply hb.congr rfl
  funext x
  have hk := Jet.sum Finset.univ fun i =>
    (Jet.const (column (P x) V x i)).mul (ha x i)
  have he := hb.identify hk (x:=x) fun t =>
    (fixed_lift (P x) (P x).near.self_of_nhds V (q t x)).symm
  rw [he,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [column,Pi.zero_apply,zero_mul,zero_add,smul_apply,smul_eq_mul,mul_comm]

include G₁ in
lemma TensorJet.momentum :
    ∃ p : Form X, ∀ V : SpatialVectorField X, Regular V →
      Jet (fun t y => (D t).momentumCovector y (V y)) (fun y => p y (V y)) := by
  apply form_exists
  intro V hv
  obtain ⟨f,hf,_⟩ := G₁.momentum_exists hv
  exact ⟨f,hf⟩

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
