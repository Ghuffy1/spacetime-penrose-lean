import JSPPenrose.ConformalFactorPath
import JSPPenrose.VelocityParameter

/-! Powers of the conformal factor and the value of the transformed data at parameter zero. -/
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

variable (D) in
def path (hf : C∞ f) (t : ℝ) : SmoothInitialData X :=
  (D t).conformal (factor f t) (factor_smooth hf t) (factor_pos f t)

omit [T2Space X] in
lemma initial (hd : D 0 = d) (hf : C∞ f) : path D hf 0 = d := by
  simp only [path,hd,SmoothInitialData.conformal,factor_zero,one_pow,one_smul]

omit [T2Space X]

lemma factor_rate (hf : C∞ f) (hb : Bdd f) : Jet (factor f) f :=
  (Polynomial.affine (a:=fun _ => 1) contMDiff_const hf).reparam
    ((small hb).mono fun _ h => h.1)

lemma factor_two (hf : C∞ f) (hb : Bdd f) :
    Jet (fun t y => factor f t y ^ 2) (fun y => 2 * f y) := by
  have r := factor_rate hf hb
  apply (r.mul r).congr
  · simp only [sq]
  funext y
  simp only [factor_zero]
  ring

lemma factor_four (hf : C∞ f) (hb : Bdd f) :
    Jet (fun t y => factor f t y ^ 4) (fun y => 4 * f y) := by
  have r := factor_two hf hb
  apply (r.mul r).congr
  · simp only [← pow_add]
  funext y
  simp only [factor_zero]
  ring

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
