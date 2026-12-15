import JSPPenrose.PolynomialData

/-! Exact realization of the input jets by a positive quadratic metric and an affine second fundamental form. -/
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

namespace Polynomial

variable (h : Fields d A L)

lemma initial : data h 0 = d := by
  have hg : metric d A 0 = d.metric.inner := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    simp [metric_value h.metric_symm]
  have hk : tensor d L 0 = d.secondFundamentalForm := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro z
    simp [tensor_value]
  simp only [data,hg,hk]

omit [T2Space X] in
lemma affine (ha : C∞ a) (hb : C∞ b) :
    Jet (fun t y => a y + t * b y) b := by
  apply ((Jet.fixed ha).add (Jet.param.mul (Jet.fixed hb))).congr rfl
  funext y
  simp

omit [T2Space X] in
lemma quadratic (ha : C∞ a) (hb : C∞ b) (hc : C∞ c) :
    Jet (fun t y => a y + 2*t * b y + 2*t*t * c y) (fun y => 2 * b y) := by
  have hd := (Jet.const 2).mul (Jet.param (X := X))
  have hg := ((Jet.fixed ha).add (hd.mul (Jet.fixed hb))).add
    ((hd.mul Jet.param).mul (Jet.fixed hc))
  apply hg.congr rfl
  funext y
  simp

lemma metric_jet : MetricJet d (data h) A := by
  refine ⟨initial h,h.metric_reg,h.metric_symm,?_⟩
  intro V W hv hw
  have hu := h.metric_reg V hv
  exact (quadratic (pair_reg d hv hw) (pair_reg d hu hw)
    (pair_reg d hu (h.metric_reg _ hw))).congr
      (funext fun t => funext fun y => (metric_value h.metric_symm t (V y) (W y)).symm) rfl

lemma tensor_jet : TensorJet d (data h) A L := by
  refine ⟨metric_jet h,h.tensor_reg,?_⟩
  intro V W hv hw
  have hn : C∞ (fun y => 𝑔 y (L y (V y)) (W y) - 𝑡 y / 2 * 𝑔 y (V y) (W y)) :=
    (pair_reg d (h.tensor_reg _ hv) hw).sub ((half_regular d h.tensor_reg).mul (pair_reg d hv hw))
  exact (affine (tensor_reg d hv hw) hn).congr
    (funext fun t => funext fun y => (tensor_value d L t (V y) (W y)).symm) rfl

end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
