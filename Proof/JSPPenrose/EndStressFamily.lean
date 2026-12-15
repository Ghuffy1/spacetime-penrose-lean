import JSPPenrose.EndStressResponse

/-! Identification of the trace-reversed tensor variation with the family carrying prescribed momentum. -/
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

namespace EndStress
variable (Z₀ : Dyads X)

omit [T2Space X]

lemma value (d : SmoothInitialData X) (v u : SpatialTangent x) :
    d.metric.inner x (deformation Z₀ d x v) u = Z₀.stressForm d x v u := by
  simp only [deformation,Finset.sum_apply,sum_apply,Dust.dyad,one_smul,add_apply,
    smulRight_apply,map_sum,map_add,map_smul,smul_apply,smul_eq_mul,
    Z₀.stressForm_value,Dyads.formAt]

lemma vanishes (d : SmoothInitialData X) (p : BoundaryPoint X) :
    deformation Z₀ d p.val = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [deformation,Finset.sum_apply,sum_apply,Dust.dyad,one_smul,add_apply,
    smulRight_apply,Z₀.zero _ _ p.property,map_zero,zero_apply,zero_smul,smul_zero,add_zero,
    Finset.sum_const_zero]

lemma trace (d : SmoothInitialData X) (x : X) :
    Dust.trace (deformation Z₀ d) x = d.intrinsicTrace (Z₀.stressForm d) x := by
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  let B := stdOrthonormalBasis ℝ (SpatialTangent x)
  rw [Dust.trace,trace_sum d x B,d.intrinsicTrace_eq_sum _ x B]
  exact Finset.sum_congr rfl fun i _ => value Z₀ d _ _

lemma tensor (d : SmoothInitialData X) (t : ℝ) (x : X) :
    Polynomial.tensor d (deformation Z₀ d) t x = (Z₀.family d t).secondFundamentalForm x := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro u
  rw [Polynomial.tensor_value,value,trace]
  rfl

end EndStress

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
