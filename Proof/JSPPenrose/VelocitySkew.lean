import JSPPenrose.VelocityMixed

/-! Cyclic trace cancels the skew part of the connection contribution to momentum. -/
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

namespace MetricJet
include H

lemma skew (hu : Regular U) (hv : Regular V) :
    𝑔 x (S x (C U V x)) (U x) =
      𝑔 x (((S x).comp (P₁ V x)) (U x)) (U x) +
      𝑔 x (((S x).comp (directional d A V x)) (U x)) (U x) -
      𝑔 x (((P₁ V x).comp (S x)) (U x)) (U x) := by
  rw [Parallel.self,show S x (U x) = Twist.raised d U x from rfl,H.formula hu hv (raised_regular d hu),
    dop_symm H.smooth H.symmetric hu hv (Twist.raised d U x)]
  simp only [comp_apply,Parallel.self,directional_apply H.smooth H.symmetric hu]
  rfl

lemma skew_trace (E : Frame d x B) (hv : Regular V) :
    ∑ i, 𝑔 x (S x (C (B i) V x)) (B i x) =
      tr ((S x).comp (directional d A V x)) := by
  simp only [fun i => H.skew (x:=x) (E.flat i).reg hv,Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [← trace_dual d _ _ E.resolve ((S x).comp (P₁ V x)),
    ← trace_dual d _ _ E.resolve ((S x).comp (directional d A V x)),
    ← trace_dual d _ _ E.resolve ((P₁ V x).comp (S x)),commute_trace,add_sub_cancel_left]

end MetricJet

include G₁ in
lemma TensorJet.correction (hv : Regular V) :
    ∃ a, Jet (fun t y => tr ((shape (D t) y).comp ((D t).connection V y))) a ∧
      ∀ x, Flat d x V → a x = tr ((S x).comp (directional d A V x)) := by
  have hk := G₁.op.comp (G₁.metric.connection_op hv)
  obtain ⟨a,ha⟩ := hk.trace_exists d
  refine ⟨a,ha,?_⟩
  intro x hx
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,E,_⟩ := Parallel.frame d x (stdOrthonormalBasis ℝ (SpatialTangent x))
  rw [hk.trace_rate E ha,← G₁.metric.skew_trace E hv]
  apply Finset.sum_congr rfl
  intro i _
  change 𝑔 x (shape (D 0) x (C (B i) V x) + 𝑅 x ((D 0).connection V x (B i x))) (B i x) = _
  rw [G₁.metric.zero,hx.jet,zero_apply,map_zero,add_zero]

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
