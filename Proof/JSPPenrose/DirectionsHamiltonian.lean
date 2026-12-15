import JSPPenrose.DirectionsCombined

/-! Linearity of the first variation of energy. -/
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

variable (h : Good d A L T) (k : Good d A' L' T')

omit [T2Space X] in
lemma div_add (d : SmoothInitialData X) (hv : Regular V) (hw : Regular W) :
    d.vectorDivergence (V + W) x = d.vectorDivergence V x + d.vectorDivergence W x :=
  ((HasDiv.mk (d:=d) (x:=x) hv rfl).add (HasDiv.mk hw rfl)).value

omit [T2Space X] in
lemma div_scale (d : SmoothInitialData X) (c : ℝ) (hv : Regular V) :
    d.vectorDivergence (c • V) x = c * d.vectorDivergence V x :=
  ((HasDiv.mk (d:=d) (x:=x) hv rfl).const c).value

omit [T2Space X]
include h k in
lemma Good.energy_add (x : X) :
    Dust.hamiltonian d (A + A') (L + L') (T + T') x =
      Dust.hamiltonian d A L T x + Dust.hamiltonian d A' L' T' x := by
  simp only [Dust.hamiltonian,div_add d h.regular k.regular,Pi.add_apply,
    comp_add,add_comp,Dust.tr_plus]
  ring

include h in
lemma Good.energy_scale (c : ℝ) (x : X) :
    Dust.hamiltonian d (c • A) (c • L) (c • T) x =
      c * Dust.hamiltonian d A L T x := by
  simp only [Dust.hamiltonian,div_scale d c h.regular,Pi.smul_apply,
    comp_smul,smul_comp,Dust.tr_scale]
  ring

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
