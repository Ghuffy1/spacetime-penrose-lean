import JSPPenrose.DustMetric
import JSPPenrose.DustPressure

/-! Reduction of the spatial linearization on a compact normal variation to the regularized momentum response. -/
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

namespace Dust
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000
open ContinuousLinearMap
variable {ε : ℝ} {u v : SpatialTangent x}
local notation "μ" => d.intrinsicEnergyDensity
local notation "J" => d.momentumCovector

variable (hd : d.SatisfiesDominantEnergyCondition)
local notation "j" => current d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "L" => d.tangentNorm

open Parallel
variable {ι : Type*} [Fintype ι] {B : ι → SpatialVectorField X}

local notation "S" => shape d
local notation "D" => d.secondFundamentalDerivative
local notation "τ" => tau d

/- First variation of momentum before varying the test vector.
Here A is half the raised metric variation, F is its divergence after trace reversal,
and P is the trace-reversed tensor variation applied to V. -/
variable (d) in
def spatial (A : Operator X) (F : SpatialVectorField X) (t c : X → ℝ)
    (B : ι → SpatialVectorField X) (x : X) (V P : SpatialVectorField X) :=
  d.vectorDivergence P x +
    (∑ i, D x (V x) (B i x) (A x (B i x))) -
    2 * (∑ i, D x (A x (B i x)) (B i x) (V x)) +
    δ c x (V x) - 2 * d.metric.inner x (F x) (S x (V x)) - δ t x (S x (V x))

variable (d) in
def halfMetric (f : X → ℝ) : Operator X := fun x => f x • shape d x

lemma sum_squared (H : Frame d x B) (f : X → ℝ) (v : SpatialTangent x) :
    (∑ i, D x v (B i x) (halfMetric d f x (B i x))) = f x * (δ N x v / 2) := by
  simp only [halfMetric,smul_apply,map_smul,smul_eq_mul,← Finset.mul_sum,d_norm H]
  ring

omit [T2Space X] in
lemma sum_crossed (f : X → ℝ) (B : ι → SpatialVectorField X) (v : SpatialTangent x) :
    (∑ i, D x (halfMetric d f x (B i x)) (B i x) v) = f x * crossed d B x v := by
  simp only [halfMetric,smul_apply,secondFundamentalDerivative_smul_direction,
    smul_eq_mul,← Finset.mul_sum,crossed]

include hd
lemma spatial_eq (H : Frame d x B) (h : Flat d x V) (he : 0 < ε) (hf : C∞ f) :
    spatial d (halfMetric d f) (flux d f) (f * τ) (f * N) B x V (pressure d f ε V) =
      space d f ε x (V x) := by
  have ht := (trace_density d x).mdifferentiableAt (by simp)
  have hn := (norm_density d x).mdifferentiableAt (by simp)
  have h' := (hf x).mdifferentiableAt (by simp)
  have he' : δ f x (S x (V x)) = K x (d.gradient f x) (V x) := by
    rw [← d.gradient_pairing,← Parallel.self,shape_pair]
  rw [spatial,(pressure_div hd H h he hf).value,sum_squared H,sum_crossed,flux_pair,
    mvfderiv_mul h' ht,mvfderiv_mul h' hn,Orbit.K_square]
  simp only [add_apply,smul_apply,smul_eq_mul,he']
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
