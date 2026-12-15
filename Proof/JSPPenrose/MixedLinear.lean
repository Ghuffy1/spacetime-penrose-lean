import JSPPenrose.MixedExterior
import JSPPenrose.FacesCombined

/-! Linearity of the conformal part of the simultaneous direction. -/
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

variable {e : AsymptoticEnd X}
open Normalization RestCorrection
open scoped RealInnerProductSpace
namespace Velocity.Mixed
open Directions Feasible Parallel FarField Bornology
local notation "E" => SpatialPoint
local notation "𝓕" => cocompact SpatialPoint
local notation "χ" => e.chart.symm
local notation "𝐶" => e.toSmoothCoordinateChart
variable {A L A' L' : Operator X} {V₁ V₂ : SpatialVectorField X}
    {p p' : E} {Z : Dyads X} {k : ℝ}

open Directions.Conformal
variable {u : X → ℝ} {P : Potential e d} {a b a' b' : ℝ}
    {φ ψ φ' ψ' : Slots d → ℝ}

omit [T2Space X]

lemma metric_add (f g : X → ℝ) : metric (f+g) = metric f + metric g := by
  funext y
  simp only [Conformal.metric,isotropic,Pi.smul_apply,Pi.add_apply,smul_eq_mul,mul_add,add_smul]

lemma metric_smul (k : ℝ) (f : X → ℝ) : metric (k • f) = k • metric f := by
  funext y
  simp only [Conformal.metric,isotropic,Pi.smul_apply,smul_eq_mul,smul_smul,mul_left_comm (2:ℝ) k]

lemma field_add (d : SmoothInitialData X) (f g : X → ℝ) :
    stressField d (f+g) = stressField d f + stressField d g := by
  funext y
  simp only [stressField,Pi.add_apply,mul_add,add_smul]

lemma field_smul (d : SmoothInitialData X) (k : ℝ) (f : X → ℝ) :
    stressField d (k • f) = k • stressField d f := by
  funext y
  simp only [stressField,Pi.smul_apply,smul_eq_mul,smul_smul,mul_left_comm (2:ℝ) k]

lemma flux_add (d : SmoothInitialData X) (hf : C∞ f) (hg : C∞ g) :
    Conformal.flux d (f+g) = Conformal.flux d f + Conformal.flux d g := by
  funext y
  apply same d
  intro v
  rw [Pi.add_apply,map_add,add_apply,flux_pair,flux_pair,flux_pair,
    diff_add hf hg,mul_add]

lemma flux_smul (d : SmoothInitialData X) (k : ℝ) (hf : C∞ f) :
    Conformal.flux d (k • f) = k • Conformal.flux d f := by
  funext y
  apply same d
  intro v
  rw [Pi.smul_apply,map_smul,smul_apply,smul_eq_mul,flux_pair,flux_pair,
    diff_scale k hf,mul_left_comm]

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
