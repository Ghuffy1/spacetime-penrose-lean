import JSPPenrose.DirectionsConformalResponse

/-! Addition of finite families of metric, stress, divergence and ray variations. -/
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

omit [T2Space X] in
lemma zero (d : SmoothInitialData X) : Good d 0 0 0 :=
  stress Dust.reg_zero (Dust.sym_zero d)

omit [T2Space X] in
lemma empty (d : SmoothInitialData X) (w : X → ℝ) : Relates d w 0 0 0 0 := by
  intro z _ B _ V _ _
  rw [stress_response,Pi.zero_apply,Pi.zero_apply,zero_comp,Dust.tr_nil]
  have he : applyField (0 : Operator X) V = 0 := rfl
  rw [he,(Dust.zero_div d z.base).value]
  simp

variable {α : Type*} {I : Finset α} {F₁ F₂ : α → Operator X}
    {F₃ : α → SpatialVectorField X} {F₄ : α → Slots d → ℝ}

lemma summed (hg : ∀ i, Good d (F₁ i) (F₂ i) (F₃ i))
    (hr : ∀ i, Relates d w (F₁ i) (F₂ i) (F₃ i) (F₄ i)) (I : Finset α) :
    Good d (∑ i ∈ I, F₁ i) (∑ i ∈ I, F₂ i) (∑ i ∈ I, F₃ i) ∧
    Relates d w (∑ i ∈ I, F₁ i) (∑ i ∈ I, F₂ i) (∑ i ∈ I, F₃ i) (∑ i ∈ I, F₄ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using And.intro (zero d) (empty d w)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hg i).add ih.1,Relates.add (hg i) ih.1 (hr i) ih.2⟩

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
