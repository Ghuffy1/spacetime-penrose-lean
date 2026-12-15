import JSPPenrose.ParallelRicci

/-! The spatial derivative of Ricci as a single contraction of the curvature derivative. -/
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

namespace Parallel
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 110000
open ContinuousLinearMap
variable {ι : Type*} [Fintype ι] {u v : SpatialTangent x} {U Z : SpatialVectorField X}

variable {B : ι → SpatialVectorField X}

variable (H : Frame d x B)

def action (d : SmoothInitialData X) (V W : SpatialVectorField X) : Operator X :=
  fun x => ((d.riemannTensor x).flip (W x)).flip (V x)

omit [T2Space X] in
lemma action_eval (d : SmoothInitialData X) (h : Regular V) (k : Regular W) (l : Regular U) :
    applyField (action d V W) U = d.curvatureOnFields U W V := by
  funext y
  rw [applyField,action,flip_apply,flip_apply,d.riemannTensor_eq (l y) (k y) (h y)]

omit [T2Space X] in
lemma action_reg (d : SmoothInitialData X) (h : Regular V) (k : Regular W) :
    SmoothOp (action d V W) := by
  intro U l
  rw [action_eval d h k l]
  exact curvature d l k h

include H
lemma ric_derivative (h : Regular V) (k : Regular W) (u : SpatialTangent x) :
    δ (ric d V W) x u = ∑ i, δ (rm d (B i) W V (B i)) x u := by
  have ht := derivative H (action_reg d h k) u
  have he (i) := action_eval d h k (H.flat i).reg
  simp only [he] at ht
  exact ht

lemma d_scalar (u : SpatialTangent x) :
    δ d.scalarCurvature x u = ∑ i, ∑ k, δ (rm d (B k) (B i) (B i) (B k)) x u := by
  rw [scalar_derivative H]
  exact Finset.sum_congr rfl fun i _ => ric_derivative H (H.flat i).reg (H.flat i).reg u

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
