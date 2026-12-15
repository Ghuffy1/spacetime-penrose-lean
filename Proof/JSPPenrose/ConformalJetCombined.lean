import JSPPenrose.ConformalJetData

/-! Combined constraints of polynomial and conformal perturbations. -/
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

theorem combined (hf : C∞ f) (hb : Bdd f)
    (h : Good d A L T) (j : TensorJet d D A L)
    (r : Relates d w A L T p)
    (r' : Relates d w (metric f) (stressField d f) (flux d f) p')
    (hw : ∀ x, 0 < w x) (hd : d.SatisfiesDominantEnergyCondition) :
    ConstraintChange (path D hf) w (p+p') :=
  (h.add (good d hf)).constraint (Relates.add h (good d hf) r r') hw hd (tensor_jet j hf hb)

theorem realized (hf : C∞ f) (hb : Bdd f)
    (h : Good d A L T) (r : Relates d w A L T p)
    (hw : ∀ x, 0 < w x) (hd : d.SatisfiesDominantEnergyCondition) :
    ConstraintChange (path (Polynomial.data h.toFields) hf) w
      (p + (8:ℝ) • confSample d w f) :=
  combined hf hb h (Polynomial.tensor_jet h.toFields) r (relates hf d w) hw hd

lemma pure_and_conformal (hf : C∞ f) (hb : Bdd f) (hg : C∞ g)
    (hw : ∀ x, 0 < w x) (hd : d.SatisfiesDominantEnergyCondition) :
    ConstraintChange (path (Polynomial.data (pure d hg).toFields) hf) w
      ((2:ℝ) • pureSample d w g + (8:ℝ) • confSample d w f) :=
  realized hf hb (pure d hg) (pure_response d w hg) hw hd

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
