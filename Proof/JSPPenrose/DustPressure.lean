import JSPPenrose.DustGravity

/-! Divergence of the full trace-reversed change of the second fundamental form in the normal direction. -/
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
def pressure (f : X → ℝ) (ε : ℝ) (V : SpatialVectorField X) :=
  d.covariantDerivative V (d.gradient f) - d.laplacian f • V + f • gravity d ε V

lemma transport (f : X → ℝ) (ε : ℝ) (V : SpatialVectorField X) (x : X) :
    δ f x (gravity d ε V x) =
      2 * K x (S x (d.gradient f x)) (V x) - d.ricciValue x (d.gradient f x) (V x) -
      τ x * K x (d.gradient f x) (V x) + J x (d.gradient f x) * J x (V x) / (μ x + ε) +
      (μ x - N x) * δ f x (V x) := by
  change δ f x ((2:ℝ) • S x (S x (V x)) - ricOp d x (V x) - τ x • S x (V x) +
    (J x (V x) / (μ x + ε)) • j x + (μ x - N x) • V x) = _
  have hs (u : SpatialTangent x) : δ f x (S x u) = K x (d.gradient f x) u := by
    rw [← d.gradient_pairing,← Parallel.self,shape_pair]
  have hr : δ f x (ricOp d x (V x)) = d.ricciValue x (d.gradient f x) (V x) := by
    rw [← d.gradient_pairing,d.metric.symm,ric_inner,ricci_swap]
  have hj : δ f x (j x) = J x (d.gradient f x) := by
    rw [← d.gradient_pairing,d.metric.symm,current_pair]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hs,hr,hj]
  rw [Orbit.K_square]
  ring

include hd

lemma pressure_div (H : Frame d x B) (h : Flat d x V) (he : 0 < ε) (hf : C∞ f) :
    HasDiv d x (pressure d f ε V)
      (space d f ε x (V x) + f x *
        (2 * J x (S x (V x)) + δ τ x (S x (V x)) + 2 * crossed d B x (V x) -
        3 * δ N x (V x) / 2) +
        2 * K x (S x (d.gradient f x)) (V x) - τ x * K x (d.gradient f x) (V x) -
        N x * δ f x (V x)) := by
  apply ((h.hessian hf).add ((gravity_div hd H h he).scale hf)).congr
  rw [transport,space]
  ring

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
