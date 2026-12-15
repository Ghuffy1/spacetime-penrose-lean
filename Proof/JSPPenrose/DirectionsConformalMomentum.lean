import JSPPenrose.DirectionsConformalDiv
import JSPPenrose.DirectionsTrace

/-! Conformal momentum variation with the variation of the connection included. -/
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

lemma momentum (hf : C∞ f) (E : Frame d x B) (hv : Flat d x V) :
    Dust.spatial d (metric f) (flux d f) (Dust.trace (metric f)) (Dust.traceShape d (metric f))
      B x V (applyField (stressField d f) V) =
        -2 * f x * 𝑗 x (V x) + 4 * K x (d.gradient f x) (V x) := by
  have hr : C∞ ((2:ℝ) • f) := contMDiff_const.mul hf
  have ht := trace_density d
  rw [Dust.spatial,stress_div hf hv,metric_trace,metric_shape,flux_pair,
    mvfderiv_mul ((hr x).mdifferentiableAt (by simp)) ((ht x).mdifferentiableAt (by simp)),
    diff_scale 6 hf]
  simp only [metric_apply,map_smul,secondFundamentalDerivative_smul_direction,
    add_apply,smul_apply,smul_eq_mul,← Finset.mul_sum,trace_derivative E,
    trace_divergence E hv,diff_scale 2 hf,Pi.smul_apply]
  rw [← d.gradient_pairing f x (S x (V x)),Dust.metric_inner,d.momentumCovector_apply,tau]
  ring

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
