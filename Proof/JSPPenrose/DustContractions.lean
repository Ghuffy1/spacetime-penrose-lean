import JSPPenrose.DustDyad

/-! Contraction of the full covariant derivative of the second form against a metric dyad. -/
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

variable {Y Z : SpatialVectorField X}
local notation "𝑔" => d.metric.inner

omit [T2Space X]

lemma Frame_resolve (H : Frame d x B) (l : SpatialTangent x →L[ℝ] ℝ)
    (v : SpatialTangent x) :
    (∑ i, 𝑔 x v (B i x) * l (B i x)) = l v := by
  have he := congrArg l (H.resolve v)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  exact (Finset.sum_congr rfl fun i _ => by rw [d.metric.symm x v (B i x)]).trans he

lemma sum_last (H : Frame d x B) (f : X → ℝ) (V W : SpatialVectorField X) (v : SpatialTangent x) :
    (∑ i, D x v (B i x) (dyad d f V W x (B i x))) =
      2 * f x * D x v (V x) (W x) := by
  simp only [dyad,smul_apply,add_apply,smulRight_apply,map_smul,map_add,smul_eq_mul,
    show ∀ i w, D x v (B i x) w = D x v w (B i x) from fun i w => d.secondFundamentalDerivative_symmetric x v (B i x) w,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Frame_resolve H,Frame_resolve H,d.secondFundamentalDerivative_symmetric x v (W x) (V x)]
  ring

lemma sum_first (H : Frame d x B) (f : X → ℝ) (V W : SpatialVectorField X) (v : SpatialTangent x) :
    (∑ i, D x (dyad d f V W x (B i x)) (B i x) v) =
      f x * (D x (W x) (V x) v + D x (V x) (W x) v) := by
  simp only [dyad,smul_apply,add_apply,smulRight_apply,secondFundamentalDerivative_smul_direction,
    secondFundamentalDerivative_add_direction,smul_eq_mul,
    show ∀ i u, D x u (B i x) v = D x u v (B i x) from fun i u => d.secondFundamentalDerivative_symmetric x u (B i x) v,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Frame_resolve H,Frame_resolve H,d.secondFundamentalDerivative_symmetric x (W x) v (V x),
    d.secondFundamentalDerivative_symmetric x (V x) v (W x)]

end Dust
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
