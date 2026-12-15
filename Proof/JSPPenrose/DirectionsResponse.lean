import JSPPenrose.DirectionsMomentum

/-! Combining active derivatives at all finite ray slots. -/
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

/-- The finite part of the active constraint response. The value at infinity
is left free so that a strict conformal variation can be added. -/
def Relates (d : SmoothInitialData X) (w : X → ℝ)
    (A L : Operator X) (T : SpatialVectorField X) (p : Slots d → ℝ) : Prop :=
  ∀ z : Ray d, ∀ n : ℕ, ∀ B : Fin n → SpatialVectorField X, Frame d z.base B →
    ∀ V, Flat d z.base V → V z.base = z.v →
      p (some z) = Dust.response d A L T B z.base V / w z.base

include h k in
lemma Good.add_response (B : ι → SpatialVectorField X) (x : X) (hv : Regular V) :
    Dust.response d (A + A') (L + L') (T + T') B x V =
      Dust.response d A L T B x V + Dust.response d A' L' T' B x V := by
  rw [Dust.response,h.energy_add k,h.momentum_add k _ _ hv,Dust.response,Dust.response]
  simp only [Pi.add_apply,add_apply,map_add]
  ring

include h in
lemma Good.scale_response (c : ℝ) (B : ι → SpatialVectorField X) (x : X) (hv : Regular V) :
    Dust.response d (c • A) (c • L) (c • T) B x V =
      c * Dust.response d A L T B x V := by
  rw [Dust.response,h.energy_scale,h.momentum_scale _ _ _ hv,Dust.response]
  simp only [Pi.smul_apply,smul_apply,map_smul,smul_eq_mul]
  ring

include h k in
lemma Relates.add (hr : Relates d w A L T p) (hs : Relates d w A' L' T' p') :
    Relates d w (A + A') (L + L') (T + T') (p+p') := by
  intro z n B E V hv he
  rw [Pi.add_apply,hr z n B E V hv he,hs z n B E V hv he,h.add_response k _ _ hv.reg,add_div]

include h in
lemma Relates.scale (hr : Relates d w A L T p) (c : ℝ) :
    Relates d w (c • A) (c • L) (c • T) (c • p) := by
  intro z n B E V hv he
  rw [Pi.smul_apply,smul_eq_mul,hr z n B E V hv he,h.scale_response _ _ _ hv.reg,mul_div_assoc]

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
