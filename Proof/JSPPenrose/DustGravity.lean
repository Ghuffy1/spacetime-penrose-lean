import JSPPenrose.ParallelKinetic
import JSPPenrose.DustFlux

/-! Divergence of the trace-reversed spatial evolution tensor with regularized rank-one stress. -/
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

variable (d) in
def gravity (ε : ℝ) (V : SpatialVectorField X) : SpatialVectorField X :=
  (2:ℝ) • raised d (raised d V) - applyField (ricOp d) V - τ • raised d V +
    stress d ε V + (μ - N) • V

variable (d) in
def crossed (B : ι → SpatialVectorField X) (x : X) (v : SpatialTangent x) :=
  ∑ i, D x (S x (B i x)) (B i x) v

include hd

lemma gravity_div (H : Frame d x B) (h : Flat d x V) (he : 0 < ε) :
    HasDiv d x (gravity d ε V)
      (2 * J x (S x (V x)) + δ τ x (S x (V x)) + 2 * crossed d B x (V x) -
        τ x * J x (V x) + divergence d ε x (V x) - 3 * δ N x (V x) / 2) := by
  have hr : HasDiv d x (applyField (ricOp d) V) (δ d.scalarCurvature x (V x) / 2) :=
    ⟨ric_smooth d V h.reg,divergence_ricci h⟩
  have ht : C∞ (μ - N) := d.intrinsicEnergyDensity_smooth.sub (norm_density d)
  apply ((((((shape_squared H h).const 2).sub hr).sub
    (h.shape_div.scale (trace_density d))).add (stress_div hd he h)).add (h.zero.scale ht)).congr
  rw [mvfderiv_sub ((d.intrinsicEnergyDensity_smooth x).mdifferentiableAt (by simp))
    ((norm_density d x).mdifferentiableAt (by simp)),sub_apply,moving_density]
  simp only [momentumCovector_apply,Twist.raised,tau,crossed]
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
