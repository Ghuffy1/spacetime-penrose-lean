import JSPPenrose.ParallelTrace

/-! Differentiating the squared norm of the second fundamental form using a frame parallel at the chosen point. -/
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

local notation "S" => shape d
local notation "K" => d.secondFundamentalForm
local notation "N" => d.intrinsicTensorNormSq d.secondFundamentalForm
local notation "D" => d.secondFundamentalDerivative

variable (d) in
def squared : Operator X := fun x => (shape d x).comp (shape d x)

omit [T2Space X] in
lemma self (v w : SpatialTangent x) :
    d.metric.inner x (shape d x v) w = d.metric.inner x v (shape d x w) := by
  rw [d.metric.symm x v,shape_pair,shape_pair,d.tensor_symmetric]

omit [T2Space X] in
lemma norm_trace (x : X) : tr (squared d x) = N x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [trace_sum d x e,← shape_square d x e]
  apply Finset.sum_congr rfl
  intro i _
  rw [squared,comp_apply,self]

omit [T2Space X] in
lemma square_derivative (h : Flat d x V) (v : SpatialTangent x) :
    δ (pair d (applyField (squared d) V) V) x v =
      2 * D x v (V x) (S x (V x)) := by
  have he : pair d (applyField (squared d) V) V = pair d (raised d V) (raised d V) := by
    funext y
    exact self _ _
  rw [he,derivative_pair (raised_regular d h.reg) (raised_regular d h.reg),
    d.metric.symm x (raised d V x),raised_deriv h.reg,h.jet,zero_apply,map_zero,zero_apply,
    add_zero,two_mul]
  rfl

include H in
lemma d_norm (v : SpatialTangent x) :
    δ N x v = 2 * ∑ i, D x v (B i x) (S x (B i x)) := by
  have hs : SmoothOp (squared d) := fun _ h => raised_regular d (raised_regular d h)
  rw [show N = fun y => tr (squared d y) from funext fun y => (norm_trace y).symm,
    derivative H hs,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => square_derivative (H.flat i) v

end Parallel
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
