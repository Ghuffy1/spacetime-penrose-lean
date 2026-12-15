import JSPPenrose.DirectionsAlgebra

/-! Trace-reversed divergences are preserved under addition and real scalar multiplication. -/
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

namespace Directions
variable {A' L' : Operator X} {T' : SpatialVectorField X}
  {p p' : Slots d → ℝ} {c₁ : ℝ}

variable (h : Good d A L T) (k : Good d A' L' T')

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma diff_add (hf : C∞ f) (hg : C∞ g) (v : SpatialTangent x) :
    δ (f+g) x v = δ f x v + δ g x v := by
  rw [mvfderiv_add ((hf x).mdifferentiableAt (by simp))
    ((hg x).mdifferentiableAt (by simp)),add_apply]

omit [T2Space X] [IsManifold (𝓡∂ 3) ∞ X] in
lemma diff_scale (c : ℝ) (hf : C∞ f) (v : SpatialTangent x) :
    δ (c • f) x v = c * δ f x v := by
  have hs : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun _ : X => c) x := mdifferentiableAt_const
  change δ ((fun _ : X => c) * f) x v = _
  rw [mvfderiv_mul hs ((hf x).mdifferentiableAt (by simp)),mvfderiv_const]
  simp

include h k in
lemma Good.add : Good d (A + A') (L + L') (T + T') := by
  refine ⟨⟨add_reg h.metric_reg k.metric_reg,add_symmetric h.metric_symm k.metric_symm,
      add_reg h.tensor_reg k.tensor_reg,add_symmetric h.tensor_symm k.tensor_symm⟩,
    fun y => (h.regular y).add_section (k.regular y),?_⟩
  intro y V hv
  apply ((h.divergence y V hv).add (k.divergence y V hv)).congr
  rw [tr_add,diff_add (trace_reg d h.metric_reg) (trace_reg d k.metric_reg),
    Pi.add_apply,map_add,add_apply]
  ring

include h in
lemma Good.scale (c : ℝ) : Good d (c • A) (c • L) (c • T) := by
  refine ⟨⟨scaled_reg c h.metric_reg,scaled_symmetric c h.metric_symm,
      scaled_reg c h.tensor_reg,scaled_symmetric c h.tensor_symm⟩,?_,?_⟩
  · intro y
    have hs : SD (fun _ : X => c) y := contMDiffAt_const
    exact hs.smul_section (h.regular y)
  intro y V hv
  apply ((h.divergence y V hv).const c).congr
  rw [tr_scale,diff_scale c (trace_reg d h.metric_reg),Pi.smul_apply,map_smul,
    smul_apply,smul_eq_mul,mul_add]

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
