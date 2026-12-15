import JSPPenrose.DirectionsHamiltonian

/-! Linearity of the intrinsic spatial response. -/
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

include h k in
lemma Good.momentum_add (B : ι → SpatialVectorField X) (x : X) (hv : Regular V) :
    Dust.spatial d (A + A') (T + T') (Dust.trace (A + A')) (Dust.traceShape d (A + A'))
      B x V (applyField (L + L') V) =
    Dust.spatial d A T trA 𝑠 B x V (applyField L V) +
      Dust.spatial d A' T' (Dust.trace A') (Dust.traceShape d A') B x V (applyField L' V) := by
  have he : applyField (L + L') V = applyField L V + applyField L' V := rfl
  simp only [Dust.spatial,he,div_add d (h.tensor_reg _ hv) (k.tensor_reg _ hv),
    tr_add,mixed_add, diff_add (trace_reg d h.metric_reg) (trace_reg d k.metric_reg),
    diff_add (mixed_reg d h.metric_reg) (mixed_reg d k.metric_reg),
    Pi.add_apply,add_apply,map_add,secondFundamentalDerivative_add_direction,Finset.sum_add_distrib]
  ring

include h in
lemma Good.momentum_scale (c : ℝ) (B : ι → SpatialVectorField X) (x : X) (hv : Regular V) :
    Dust.spatial d (c • A) (c • T) (Dust.trace (c • A)) (Dust.traceShape d (c • A))
      B x V (applyField (c • L) V) =
    c * Dust.spatial d A T trA 𝑠 B x V (applyField L V) := by
  have he : applyField (c • L) V = c • applyField L V := rfl
  simp only [Dust.spatial,he,div_scale d c (h.tensor_reg _ hv),
    tr_scale,mixed_scale,diff_scale c (trace_reg d h.metric_reg),
    diff_scale c (mixed_reg d h.metric_reg),Pi.smul_apply,smul_apply,map_smul,
    secondFundamentalDerivative_smul_direction,smul_eq_mul,← Finset.mul_sum]
  ring

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
