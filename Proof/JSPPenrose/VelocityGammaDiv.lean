import JSPPenrose.VelocityContraction

/-! Divergence of the contracted connection variation in a parallel frame. -/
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

omit [T2Space X] in
lemma along_flat (h : Regular V) (k : Flat d x W) :
    along W (pair d V W) x = 𝑔 x (d.connection V x (W x)) (W x) := by
  rw [along,derivative_pair h k.reg,k.jet,zero_apply,map_zero,add_zero]

omit [T2Space X] in
lemma divergence_frame (E : Frame d x B) (V : SpatialVectorField X) :
    d.vectorDivergence V x = ∑ i, 𝑔 x (d.connection V x (B i x)) (B i x) :=
  trace_dual d _ _ E.resolve _

namespace MetricJet
include H

lemma contracted_flat (E : Frame d x B) (ht : Diverges d A T) (hr : Regular T)
    (hw : Flat d x W) :
    ∑ i, 𝑔 x (d.connection (C (B i) (B i)) x (W x)) (W x) =
      2 * 𝑔 x (d.connection T x (W x)) (W x) +
        𝑔 x (d.connection (d.gradient trA) x (W x)) (W x) := by
  have hg : Regular (d.gradient trA) := fun y =>
    d.gradient_smooth (trace_reg d H.smooth y)
  have he := H.contracted_derivative E ht hw.reg (W x)
  have heq : (fun y => 2 * pair d T W y + along W trA y) =
      (fun y => 2 * pair d T W y) + pair d (d.gradient trA) W := by
    funext y
    simp only [Pi.add_apply,pair,d.gradient_pairing,along]
  have hs : C∞ (fun y => 2 * pair d T W y) :=
    contMDiff_const.mul (pair_reg d hr hw.reg)
  rw [heq,mvfderiv_add ((hs x).mdifferentiableAt (by simp))
    ((pair_reg d hg hw.reg x).mdifferentiableAt (by simp)),add_apply] at he
  rw [← along_flat hr hw,← along_flat hg hw,along,← along_two W (pair_reg d hr hw.reg)]
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro i _
  exact (along_flat (H.connection_reg (E.flat i).reg (E.flat i).reg) hw).symm

lemma contracted_divergence (E : Frame d x B) (ht : Diverges d A T) (hr : Regular T) :
    ∑ i, d.vectorDivergence (C (B i) (B i)) x =
      2 * d.vectorDivergence T x + d.laplacian trA x := by
  simp only [← div_grad,divergence_frame E]
  rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => H.contracted_flat E ht hr (E.flat i)

end MetricJet

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
