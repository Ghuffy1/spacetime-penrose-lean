import JSPPenrose.VelocityCovariant

/-! The covariant derivative is tensorial in the second slot and defines a smooth endomorphism. -/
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

local notation "P₁" => dop d A

def chosenWindow (x : X) := Classical.choice (Local.window x)

/-- The variation tensor differentiated in the direction W. -/
def directional (d : SmoothInitialData X) (A : Operator X) (W : SpatialVectorField X) :
    Operator X := fun x =>
  ∑ i, (d.metric.inner x (dop d A ((chosenWindow x).dual d i) x (W x))).smulRight
    ((chosenWindow x).field i x)

lemma directional_apply (h : SmoothOp A) (hs : Dust.Symmetric d A)
    (hv : Regular V) (w : SpatialVectorField X) :
    directional d A w x (V x) = P₁ V x (w x) := by
  let P := chosenWindow x
  have he := P.near.self_of_nhds.frame (P₁ V x (w x))
  rw [directional,sum_apply]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  rw [smulRight_apply,dop_symm h hs (P.dual_reg d i) hv,
    d.metric.symm x (P₁ V x (w x))]
  exact congrArg (fun a => a • P.field i x) (d.gradient_pairing _ _ _)

lemma directional_reg (h : SmoothOp A) (hs : Dust.Symmetric d A) (hw : Regular W) :
    SmoothOp (directional d A W) := by
  intro V hv
  have he : applyField (directional d A W) V = applyField (P₁ V) W :=
    funext fun _ => directional_apply h hs hv W
  rw [he]
  exact dop_reg d h hv _ hw

lemma dop_congr (h : SmoothOp A) (hs : Dust.Symmetric d A)
    (hv : Regular V) (hw : Regular W) (hx : V x = W x) : P₁ V x = P₁ W x := by
  ext u
  obtain ⟨U,_,hu⟩ := through_vector u
  rw [← hu,← directional_apply h hs hv U,hx,directional_apply h hs hw U]

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
