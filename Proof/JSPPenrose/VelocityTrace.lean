import JSPPenrose.VelocityDirectional
import JSPPenrose.VelocityGammaPair
import JSPPenrose.DustCompact

/-! Tracing the derivative of the metric variation and its trace reversal. -/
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

lemma trace_reg (d : SmoothInitialData X) (h : SmoothOp A) : C∞ (Dust.trace A) := by
  intro x
  obtain ⟨P⟩ := Local.window x
  have hr : C∞ (fun y => ∑ i, pair d (applyField A (P.field i)) (P.dual d i) y) :=
    contMDiff_finsetSum (fun i _ => pair_reg d (h _ (P.field_reg i)) (P.dual_reg d i))
  apply (hr x).congr_of_eventuallyEq
  filter_upwards [P.near] with y hy using trace_window (d := d) hy (A y)

lemma directional_trace (h : SmoothOp A) (hs : Dust.Symmetric d A) (W : SpatialVectorField X) :
    tr (directional d A W x) = δ (Dust.trace A) x (W x) := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,E,_⟩ := Parallel.frame d x (stdOrthonormalBasis ℝ (SpatialTangent x))
  rw [trace_dual d _ _ E.resolve,show Dust.trace A = fun y => tr (A y) from rfl,
    Parallel.derivative E h]
  apply Finset.sum_congr rfl
  intro i _
  rw [directional_apply h hs (E.flat i).reg,dop_pair h hs (E.flat i).reg (E.flat i).reg,
    (E.flat i).jet,zero_apply,map_zero,map_zero,zero_apply,add_zero,add_zero]

def Diverges (d : SmoothInitialData X) (A : Operator X) (T : SpatialVectorField X) :=
  ∀ x V, Flat d x V →
    HasDiv d x (applyField A V) (d.metric.inner x (T x) (V x) + δ (Dust.trace A) x (V x))

lemma dop_trace (h : SmoothOp A) (hs : Dust.Symmetric d A)
    (ht : Diverges d A T) (hw : Regular W) :
    tr (P₁ W x) = 𝑔 x (T x) (W x) + δ trA x (W x) := by
  obtain ⟨U,hu,he⟩ := extend d (W x)
  rw [← dop_congr h hs hu.reg hw he,← he]
  have he' : P₁ U x = d.connection (applyField A U) x := by
    rw [dop,hu.jet,comp_zero,sub_zero]
  rw [he']
  exact (ht x U hu).value

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
