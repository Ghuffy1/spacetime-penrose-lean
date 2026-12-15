import JSPPenrose.DirectionsConstraint

/-! The two contractions of the covariant derivative of the second fundamental form. -/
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
lemma trace_slot (hv : Flat d x V) (v : SpatialTangent x) :
    δ (pair d (raised d V) V) x v = 𝒟 x v (V x) (V x) := by
  rw [derivative_pair (raised_regular d hv.reg) hv.reg,raised_deriv hv.reg,hv.jet,
    zero_apply,map_zero,zero_apply,add_zero,map_zero,add_zero]

lemma trace_derivative (E : Frame d x B) (v : SpatialTangent x) :
    ∑ i, 𝒟 x v (B i x) (B i x) = δ τ x v := by
  have hs : SmoothOp (shape d) := fun _ hv => raised_regular d hv
  refine Eq.trans ?_ (Parallel.derivative E hs v).symm
  exact Finset.sum_congr rfl fun i _ => (trace_slot (E.flat i) v).symm

omit [T2Space X] in
lemma trace_divergence (E : Frame d x B) (hv : Flat d x V) :
    ∑ i, 𝒟 x (B i x) (B i x) (V x) = d.intrinsicDivergence x (V x) := by
  rw [← hv.shape_div.value,divergence_frame E]
  apply Finset.sum_congr rfl
  intro i _
  rw [raised_deriv hv.reg,hv.jet,zero_apply,map_zero,zero_apply,add_zero,
    d.secondFundamentalDerivative_symmetric]

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
