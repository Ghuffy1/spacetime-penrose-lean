import JSPPenrose.VelocityDivergenceShape
import JSPPenrose.VelocitySkew

/-! Differentiability of momentum against an arbitrary fixed regular field. -/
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

include G₁ in
lemma TensorJet.mean_diff (V : SpatialVectorField X) :
    along V (fun y => -(𝑡 y / 2) - 2 * 𝑠 y) x =
      -δ (halfTrace L) x (V x) - 2 * δ 𝑠 x (V x) := by
  have hf := half_regular d G₁.reg
  have hg := mixed_reg d G₁.metric.smooth
  have hr : C∞ (fun y => 2 * 𝑠 y) := contMDiff_const.mul hg
  have he : (fun y => -(𝑡 y / 2) - 2 * 𝑠 y) =
      (((fun _ : X => (0:ℝ))-halfTrace L) - (fun y => 2 * 𝑠 y)) := by
    funext y
    simp only [Pi.sub_apply,zero_sub,halfTrace]
  have hz : C∞ (fun _ : X => (0:ℝ)) := contMDiff_const
  have hs : SD ((fun _ : X => (0:ℝ)) - halfTrace L) x := (hz.sub hf) x
  rw [he,along_sub V hs (hr x),along_sub V (hz x) (hf x),
    along_const,Pi.zero_apply,zero_sub,along_two V hg,along]

include G₁ in
lemma TensorJet.momentum_exists (hv : Regular V) :
    ∃ f, Jet (fun t y => (D t).momentumCovector y (V y)) f ∧
      ∀ x, Flat d x V →
        f x = d.vectorDivergence (applyField 𝑅 V) x +
          δ trA x (S x (V x)) - tr ((S x).comp (directional d A V x)) -
          (-δ (halfTrace L) x (V x) - 2 * δ 𝑠 x (V x)) := by
  obtain ⟨a,ha,hb⟩ := G₁.correction hv
  have he := ((G₁.metric.div_moving (G₁.op V hv)).sub ha).sub (G₁.mean.diff hv)
  refine ⟨_,he.congr ?_ rfl,?_⟩
  · funext t y
    change (D t).vectorDivergence (raised (D t) V) y -
      tr ((shape (D t) y).comp ((D t).connection V y)) -
      δ (tau (D t)) y (V y) = _
    rw [divergence_raised hv,add_sub_cancel_right,momentumCovector_apply,tau]
  intro x hx
  simp only [Pi.sub_apply, hb x hx, G₁.mean_diff,G₁.metric.zero]
  rfl

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
