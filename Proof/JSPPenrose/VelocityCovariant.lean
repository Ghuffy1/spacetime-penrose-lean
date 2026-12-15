import JSPPenrose.VelocityKoszul

/-! The derivative of a symmetric endomorphism is self-adjoint in its last two slots. -/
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

/-- Covariant derivative of a spatial endomorphism, with its vector argument fixed. -/
def dop (d : SmoothInitialData X) (A : Operator X) (V : SpatialVectorField X) :
    Operator X := fun y => d.connection (applyField A V) y -
      (A y).comp (d.connection V y)

omit [T2Space X]

lemma dop_apply (u : SpatialTangent x) :
    dop d A V x u = d.connection (applyField A V) x u - A x (d.connection V x u) := rfl

lemma dop_reg (d : SmoothInitialData X) (h : SmoothOp A) (hv : Regular V) :
    SmoothOp (dop d A V) := by
  intro U hu y
  exact (cov d hu (h _ hv) y).sub_section (h _ (cov d hu hv) y)

lemma dop_pair (h : SmoothOp A) (hs : Dust.Symmetric d A) (hv : Regular V)
    (hw : Regular W) (u : SpatialTangent x) :
    δ (pair d (applyField A V) W) x u =
      𝑔 x (dop d A V x u) (W x) + 𝑔 x (A x (d.connection V x u)) (W x) +
        𝑔 x (A x (d.connection W x u)) (V x) := by
  rw [derivative_pair (h _ hv) hw,dop_apply,map_sub,sub_apply,sub_add_cancel,
    show applyField A V x = A x (V x) from rfl,hs x (V x)]

lemma dop_symm (h : SmoothOp A) (hs : Dust.Symmetric d A) (hv : Regular V)
    (hw : Regular W) (u : SpatialTangent x) :
    𝑔 x (dop d A V x u) (W x) = 𝑔 x (dop d A W x u) (V x) := by
  have he : pair d (applyField A V) W = pair d (applyField A W) V :=
    funext fun _ => hs _ _ _
  have hd := congrArg (fun f : X → ℝ => δ f x u) he
  rw [dop_pair h hs hv hw,dop_pair h hs hw hv] at hd
  linarith only [hd]

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
