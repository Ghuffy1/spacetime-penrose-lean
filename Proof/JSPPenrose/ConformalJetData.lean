import JSPPenrose.ConformalJetFactor

/-! The initial velocity of conformal changes to a varying family of data. -/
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
include H in
lemma metric_jet (hf : C∞ f) (hb : Bdd f) :
    MetricJet d (path D hf) (A + metric f) := by
  have g := good d hf
  refine ⟨initial H.zero hf,add_reg H.smooth g.metric_reg,
    add_symmetric H.symmetric g.metric_symm,?_⟩
  intro V W hv hw
  apply ((factor_four hf hb).mul (H.change _ _ hv hw)).congr
  · funext t y
    rw [path,pair,pair,conformal_metric_inner]
  funext y
  rw [H.zero,pair,factor_zero,Pi.add_apply,add_apply,metric_apply,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul]
  ring

lemma stress_trace (d : SmoothInitialData X) (f : X → ℝ) (x : X) :
    Dust.trace (stressField d f) x = -4 * f x * tau d x := by
  have hs : tr (shape d x) = tau d x := rfl
  rw [Dust.trace,stressField,Dust.tr_scale,Dust.tr_minus,Dust.tr_scale,id_trace,hs]
  ring

include G₁ in
lemma tensor_jet (hf : C∞ f) (hb : Bdd f) :
    TensorJet d (path D hf) (A + metric f) (L + stressField d f) := by
  refine ⟨metric_jet G₁.metric hf hb,add_reg G₁.reg (stress_reg d hf),?_⟩
  intro V W hv hw
  apply ((factor_two hf hb).mul (G₁.tensor _ _ hv hw)).congr
  · funext t y
    rw [path,conformal_secondFundamentalForm]
  funext y
  rw [G₁.metric.zero,factor_zero,tr_add,Pi.add_apply,Pi.add_apply,stress_trace]
  simp only [stressField,add_apply,smul_apply,sub_apply,id_apply,map_add,map_smul,
    map_sub,shape_pair,smul_eq_mul]
  ring

end Conformal

end Directions

end Velocity
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
