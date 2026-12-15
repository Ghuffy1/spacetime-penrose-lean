import JSPPenrose.PolynomialCriterion

/-! A quadratic metric variation stays positive for every real parameter. -/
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

def lower (d : SmoothInitialData X) (A : Operator X) : Bilinear X :=
  fun y => (d.metric.inner y).comp (A y)

def product (A : Operator X) : Operator X := fun y => (A y).comp (A y)

def metric (d : SmoothInitialData X) (A : Operator X) (t : ℝ) : Bilinear X :=
  fun y => d.metric.inner y + (2*t) • lower d A y + (2*t*t) • lower d (product A) y

variable {t : ℝ}

omit [T2Space X] in
lemma product_pair (hs : Dust.Symmetric d A) (v w : SpatialTangent x) :
    lower d (product A) x v w = 𝑔 x (A x v) (A x w) := by
  exact (hs x (A x v) w).trans (d.metric.symm _ _ _)

omit [T2Space X] in
lemma metric_value (hs : Dust.Symmetric d A) (t : ℝ) (v w : SpatialTangent x) :
    metric d A t x v w =
      𝑔 x v w + 2*t * 𝑔 x (A x v) w + 2*t*t * 𝑔 x (A x v) (A x w) := by
  simp only [metric,add_apply,smul_apply,smul_eq_mul,product_pair hs]
  rfl

omit [T2Space X] in
lemma symmetric (hs : Dust.Symmetric d A) (t : ℝ) (v w : SpatialTangent x) :
    metric d A t x v w = metric d A t x w v := by
  rw [metric_value hs,metric_value hs,d.metric.symm x v,hs x v w,d.metric.symm x (A x v)]

omit [T2Space X] in
lemma positive (hs : Dust.Symmetric d A) (t : ℝ) (v : SpatialTangent x) (hv : v ≠ 0) :
    0 < metric d A t x v v := by
  let u := v + (2*t) • A x v
  have hu : 0 ≤ 𝑔 x u u := by
    by_cases hz : u = 0
    · simp [hz]
    exact (d.metric.pos x u hz).le
  have he : 2 * metric d A t x v v = 𝑔 x v v + 𝑔 x u u := by
    simp only [metric_value hs,u,map_add,map_smul,add_apply,smul_apply,smul_eq_mul,
      d.metric.symm x v (A x v)]
    ring
  linarith only [he,hu,d.metric.pos x v hv]

lemma metric_smooth (h : SmoothOp A) (hs : Dust.Symmetric d A) (t : ℝ) :
    Smooth (metric d A t) := by
  apply smooth_of_global
  intro V W hv hw
  simp_rw [metric_value hs]
  exact ((pair_reg d hv hw).add (contMDiff_const.mul (pair_reg d (h _ hv) hw))).add
    (contMDiff_const.mul (pair_reg d (h _ hv) (h _ hw)))

end Polynomial

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
