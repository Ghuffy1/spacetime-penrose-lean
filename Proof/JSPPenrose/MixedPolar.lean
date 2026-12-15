import JSPPenrose.FarFieldAdmissible
import JSPPenrose.EndStressFamily

/-! Linear end profiles for the trace reversed curvature increment. -/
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

def Polar (e : AsymptoticEnd X) (d : SmoothInitialData X) (L : Operator X) (p : E) : Prop :=
  ∀ᶠ z in 𝓕, ∀ v w, d.metric.inner (e.chart.symm z)
      (L (e.chart.symm z) (e.toSmoothCoordinateChart.inverseDifferential z v))
      (e.toSmoothCoordinateChart.inverseDifferential z w) =
    ⟪Normalization.stress p (Mean.force 1 z) v,w⟫

omit [T2Space X]
lemma Polar.of_match (h : Dyads.Matches e d Z p) :
    Polar e d (EndStress.deformation Z d) p := by
  filter_upwards [h] with z hz v u
  rw [EndStress.value,Z.stressForm_value,hz]

lemma Polar.zero (e : AsymptoticEnd X) (d : SmoothInitialData X) : Polar e d 0 0 := by
  filter_upwards with z v u
  simp [Normalization.stress]

lemma Polar.add (h : Polar e d L p) (h' : Polar e d L' p') :
    Polar e d (L+L') (p+p') := by
  filter_upwards [h,h'] with z hz hz' v u
  rw [Pi.add_apply,ContinuousLinearMap.add_apply,map_add,ContinuousLinearMap.add_apply,hz,hz']
  simp only [Normalization.stress,inner_add_left,inner_sub_left,inner_add_right,
    add_smul,smul_add,real_inner_smul_left]
  ring

lemma Polar.scale (h : Polar e d L p) (k : ℝ) :
    Polar e d (k • L) (k • p) := by
  filter_upwards [h] with z hz v u
  rw [Pi.smul_apply,ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,hz]
  simp only [Normalization.stress,inner_add_left,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left]
  ring

end Velocity.Mixed
end Robinson.Moments

end JSPPenrose.FixedProfileJet.ExhaustionData
