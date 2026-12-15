import JSPPenrose.MixedLinear

/-! Conformal variations with a correcting potential and Coulomb charge. -/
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

structure ScalarPart (P : Potential e d) (u : X → ℝ) where
  value : X → ℝ
  weight : ℝ
  pole : ℝ
  slot : Slots d → ℝ
  smooth : C∞ value
  bounded : Bdd value
  relates : Relates d P.forcing (Conformal.metric value) (stressField d value) (Conformal.flux d value) slot
  limit : slot none = 8 * weight
  model : value =ᶠ[cocompact X] FarField.blend P u weight pole

namespace ScalarPart

def empty (P : Potential e d) (u : X → ℝ) : ScalarPart P u where
  value := 0
  weight := 0
  pole := 0
  slot := 0
  smooth := contMDiff_const
  bounded := constant 0
  relates := by
    have hf : C∞ (0 : X → ℝ) := contMDiff_const
    have h := Relates.scale (good d hf) (Conformal.relates hf d P.forcing) 0
    rw [← metric_smul,← field_smul,← flux_smul _ _ hf,zero_smul,zero_smul] at h
    exact h
  limit := by simp
  model := Eventually.of_forall fun y => by simp [FarField.blend]

variable (F G : ScalarPart P u)

def add : ScalarPart P u where
  value := F.value + G.value
  weight := F.weight + G.weight
  pole := F.pole + G.pole
  slot := F.slot + G.slot
  smooth := F.smooth.add G.smooth
  bounded := F.bounded.add G.bounded
  relates := by
    rw [metric_add,field_add,flux_add d F.smooth G.smooth]
    exact Relates.add (good d F.smooth) (good d G.smooth) F.relates G.relates
  limit := by rw [Pi.add_apply,F.limit,G.limit,mul_add]
  model := by
    filter_upwards [F.model,G.model] with y hy hy'
    rw [Pi.add_apply,hy,hy']
    unfold FarField.blend
    ring

def scale (k : ℝ) : ScalarPart P u where
  value := k • F.value
  weight := k * F.weight
  pole := k * F.pole
  slot := k • F.slot
  smooth := contMDiff_const.mul F.smooth
  bounded := F.bounded.smul k
  relates := by
    rw [metric_smul,field_smul,flux_smul d k F.smooth]
    exact Relates.scale (good d F.smooth) F.relates k
  limit := by rw [Pi.smul_apply,F.limit,smul_eq_mul,mul_left_comm]
  model := by
    filter_upwards [F.model] with y hy
    rw [Pi.smul_apply,hy,smul_eq_mul]
    unfold FarField.blend
    ring

end ScalarPart

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
