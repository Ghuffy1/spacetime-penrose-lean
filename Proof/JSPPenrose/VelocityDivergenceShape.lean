import JSPPenrose.VelocityMixed

/-! The divergence of the shape velocity evaluated on a parallel extension. -/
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

omit [T2Space X] in
lemma crossed (A : Operator X) (E : Frame d x B) (h : Flat d x V) :
    tr ((A x).comp (d.connection (Twist.raised d V) x)) =
      ∑ i, 𝒟 x (A x (B i x)) (B i x) (V x) := by
  rw [commute_trace,trace_dual d _ _ E.resolve]
  apply Finset.sum_congr rfl
  intro i _
  rw [comp_apply,raised_deriv h.reg,h.jet,zero_apply,map_zero,zero_apply,add_zero,
    d.secondFundamentalDerivative_symmetric]

include H in
lemma MetricJet.operator_div (ht : Diverges d A T) (hw : Regular W) :
    HasDiv d x (applyField A W)
      (𝑔 x (T x) (W x) + δ trA x (W x) + tr ((A x).comp (d.connection W x))) := by
  refine ⟨H.smooth _ hw,?_⟩
  have e := dop_trace (x := x) H.smooth H.symmetric ht hw
  rw [dop,Dust.tr_minus] at e
  exact sub_eq_iff_eq_add.mp e

include H in
lemma MetricJet.on_shape (ht : Diverges d A T) (E : Frame d x B) (h : Flat d x V) :
    HasDiv d x (applyField A (Twist.raised d V))
      (𝑔 x (T x) (S x (V x)) + δ trA x (S x (V x)) +
        ∑ i, 𝒟 x (A x (B i x)) (B i x) (V x)) := by
  rw [← crossed A E h]
  exact H.operator_div ht (raised_regular d h.reg)

def halfTrace (L : Operator X) (x : X) := Dust.trace L x / 2

lemma half_regular (d : SmoothInitialData X) (h : SmoothOp L) : C∞ (halfTrace L) := by
  have he : halfTrace L = fun y => 𝑡 y * (2:ℝ)⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [he]
  exact (trace_reg d h).mul contMDiff_const

include G₁ in
lemma TensorJet.shape_div (ht : Diverges d A T) (E : Frame d x B) (h : Flat d x V) :
    d.vectorDivergence (applyField 𝑅 V) x =
      d.vectorDivergence (applyField L V) x - δ (halfTrace L) x (V x) -
        2 * (𝑔 x (T x) (S x (V x)) + δ trA x (S x (V x)) +
          ∑ i, 𝒟 x (A x (B i x)) (B i x) (V x)) := by
  have hl : HasDiv d x (applyField L V) (d.vectorDivergence (applyField L V) x) :=
    ⟨G₁.reg _ h.reg,rfl⟩
  have e := h.zero.scale (half_regular d G₁.reg)
  rw [mul_zero,zero_add] at e
  exact ((hl.sub e).sub ((G₁.metric.on_shape ht E h).const 2)).value

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
