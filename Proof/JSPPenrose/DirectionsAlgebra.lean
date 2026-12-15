import JSPPenrose.PolynomialCompact

/-! Linear combinations of smooth symmetric fields and the two traces in the constraint response. -/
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

/-- A smooth metric and curvature direction together with a field representing
the divergence of the trace reversal of the metric coefficient. -/
structure Good (d : SmoothInitialData X) (A L : Operator X) (T : SpatialVectorField X)
    : Prop extends Polynomial.Fields d A L where
  regular : Regular T
  divergence : Diverges d A T

omit [T2Space X]

lemma add_reg (h : SmoothOp A) (k : SmoothOp A') : SmoothOp (A + A') :=
  fun V hv y => (h V hv y).add_section (k V hv y)

lemma scaled_reg (c : ℝ) (h : SmoothOp A) : SmoothOp (c • A) := by
  intro V hv y
  have hs : SD (fun _ : X => c) y := contMDiffAt_const
  exact hs.smul_section (h V hv y)

lemma add_symmetric (h : Dust.Symmetric d A) (k : Dust.Symmetric d A') :
    Dust.Symmetric d (A + A') := by
  intro y v w
  simp only [Pi.add_apply,add_apply,map_add,h y v w,k y v w]

lemma scaled_symmetric (c : ℝ) (h : Dust.Symmetric d A) :
    Dust.Symmetric d (c • A) := by
  intro y v w
  simp only [Pi.smul_apply,smul_apply,map_smul,h y v w]

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma tr_add (A A' : Operator X) :
    Dust.trace (A + A') = Dust.trace A + Dust.trace A' :=
  funext fun _ => Dust.tr_plus _ _

omit [IsManifold (𝓡∂ 3) ∞ X] in
lemma tr_scale (c : ℝ) (A : Operator X) : Dust.trace (c • A) = c • Dust.trace A :=
  funext fun _ => Dust.tr_scale _ _

lemma mixed_add (d : SmoothInitialData X) (A A' : Operator X) :
    Dust.traceShape d (A + A') = Dust.traceShape d A + Dust.traceShape d A' := by
  funext y
  change tr ((shape d y).comp (A y + A' y)) = _
  rw [comp_add,Dust.tr_plus]
  rfl

lemma mixed_scale (d : SmoothInitialData X) (c : ℝ) (A : Operator X) :
    Dust.traceShape d (c • A) = c • Dust.traceShape d A := by
  funext y
  change tr ((shape d y).comp (c • A y)) = _
  rw [comp_smul,Dust.tr_scale]
  rfl

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
