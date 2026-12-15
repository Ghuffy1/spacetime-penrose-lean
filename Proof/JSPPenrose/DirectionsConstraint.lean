import JSPPenrose.DirectionsResponse

/-! From a tensor response prescription to the actual one-sided constraint derivative. -/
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

include h in
lemma Good.constraint (r : Relates d w A L T p) (hw : ∀ x, 0 < w x)
    (hd : d.SatisfiesDominantEnergyCondition) (j : TensorJet d D A L) :
    ConstraintChange D w p := by
  obtain ⟨q,hq,hf⟩ := j.first h.divergence h.regular
  apply hq.constraint hd
  intro z
  let : RiemannianBundle (SpatialTangent : X → Type _) := ⟨d.metric.toRiemannianMetric⟩
  obtain ⟨B,E,_⟩ := Parallel.frame d z.base (stdOrthonormalBasis ℝ (SpatialTangent z.base))
  obtain ⟨V,hv,he⟩ := Parallel.extend d z.v
  rw [r z _ B E V hv he,← hf E V hv,he,mul_comm,div_mul_cancel₀ _ (hw _).ne']

include h in
lemma Good.realized (r : Relates d w A L T p) (hw : ∀ x, 0 < w x)
    (hd : d.SatisfiesDominantEnergyCondition) :
    ConstraintChange (Polynomial.data h.toFields) w p :=
  h.constraint r hw hd (Polynomial.tensor_jet h.toFields)

lemma of_compact (k : Dust.CompactTest d A L T) : Good d A L T :=
  ⟨Polynomial.fields k,k.reg,k.div⟩

omit [T2Space X] in
lemma from_matches (k : Dust.Matches d w A L T p) : Relates d w A L T p := k.2

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
