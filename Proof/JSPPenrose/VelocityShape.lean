import JSPPenrose.VelocityScalar
import JSPPenrose.OrbitPullData

/-! The variation of the shape operator from a covariant variation of the second fundamental form. -/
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

/-- L is the metric dual of the trace reversal of the change of K. -/
structure TensorJet (d : SmoothInitialData X) (D : ℝ → SmoothInitialData X)
    (A L : Operator X) : Prop where
  metric : MetricJet d D A
  reg : SmoothOp L
  tensor : ∀ V W : SpatialVectorField X, Regular V → Regular W →
    Jet (fun t y => (D t).secondFundamentalForm y (V y) (W y))
      (fun y => d.metric.inner y (L y (V y)) (W y) -
        (Dust.trace L y / 2) * d.metric.inner y (V y) (W y))

def shapeRate (d : SmoothInitialData X) (A L : Operator X) : Operator X :=
  fun y => L y - (Dust.trace L y / 2) • ContinuousLinearMap.id ℝ _ -
    (2:ℝ) • (A y).comp (shape d y)

namespace TensorJet
variable (G₁ : TensorJet d D A L)
include G₁

lemma raise (hv : Regular V) :
    ∃ W, VectorJet (fun t => raised (D t) V) W := by
  apply G₁.metric.raise
  intro W hw x
  apply ((G₁.tensor _ _ hv hw).admits x).local_eq
  filter_upwards with y t
  change (D t).secondFundamentalForm y (V y) (W y) =
    (D t).metric.inner y (W y) (shape (D t) y (V y))
  rw [(D t).metric.symm,shape_pair]

lemma rate (hv : Regular V) (hw : Regular W)
    (h : VectorJet (fun t => raised (D t) V) U) :
    𝑔 x (U x) (W x) = 𝑔 x (shapeRate d A L x (V x)) (W x) := by
  have he := (G₁.metric.raised hw h).identify (x:=x)
    (G₁.tensor _ _ hv hw) (fun t => shape_pair _ _)
  rw [G₁.metric.zero] at he
  simp only [shapeRate,sub_apply,smul_apply,id_apply,comp_apply,map_sub,map_smul,smul_eq_mul]
  exact eq_sub_of_add_eq he

lemma op : OperatorJet (fun t => shape (D t)) (applyField (shapeRate d A L)) := by
  intro V hv
  obtain ⟨U,h⟩ := G₁.raise hv
  have he : U = applyField (shapeRate d A L) V := by
    funext x
    let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
    apply ext_inner_right ℝ
    intro w
    obtain ⟨W,hw,rfl⟩ := through_vector w
    exact G₁.rate hv hw h
  rw [← he]
  exact h

end TensorJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
