import JSPPenrose.DirectionsConformal

/-! Divergence of the conformal metric and stress coefficients. -/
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

namespace Conformal

omit [T2Space X]

lemma flux_pair (f : X → ℝ) (v : SpatialTangent x) :
    𝑔 x (flux d f x) v = -4 * δ f x v := by
  change 𝑔 x ((-4:ℝ) • d.gradient f x) v = _
  rw [map_smul,smul_apply,smul_eq_mul,d.gradient_pairing]

lemma flux_div (hf : C∞ f) (d : SmoothInitialData X) :
    HasDiv d x (flux d f) (-4 * d.laplacian f x) := by
  have he : HasDiv d x (d.gradient f) (d.laplacian f x) :=
    ⟨fun y => d.gradient_smooth (hf y),congrFun (div_grad d f) x⟩
  exact he.const (-4)

lemma good (d : SmoothInitialData X) (hf : C∞ f) :
    Good d (metric f) (stressField d f) (flux d f) := by
  have hr : C∞ ((2:ℝ) • f) := contMDiff_const.mul hf
  refine ⟨⟨iso_reg hr,iso_symm d _,stress_reg d hf,stress_symm d _⟩,?_,?_⟩
  · intro y
    exact (flux_div (x:=y) hf d).reg y
  intro y V hv
  apply (iso_div hr hv).congr
  rw [flux_pair,metric_trace,diff_scale 2 hf,diff_scale 6 hf]
  ring

lemma stress_div (hf : C∞ f) (hv : Flat d x V) :
    d.vectorDivergence (applyField (stressField d f) V) x =
      2 * f x * 𝑗 x (V x) + 2 * K x (d.gradient f x) (V x) - 2 * τ x * δ f x (V x) := by
  have hr : C∞ ((2:ℝ) • f) := contMDiff_const.mul hf
  have he := (hv.shape_div.sub (hv.zero.scale (trace_density d))).scale hr
  rw [stress_apply,he.value,diff_scale 2 hf,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,
    show (τ • V) x = τ x • V x from rfl,map_sub,map_smul,smul_eq_mul,← d.gradient_pairing f x (raised d V x),
    d.metric.symm x (d.gradient f x),raised_pair,d.tensor_symmetric x (V x),
    d.momentumCovector_apply,tau]
  ring

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
