import JSPPenrose.AMOuterCoframe
import JSPPenrose.AmbientRegularLevelPersistence

/-! Linearity of parallel initial-data axes and their end normalizations. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 105000



local notation "ι₃" => (𝓡∂ 3)
local notation "ι₁" => 𝓘(ℝ,ℝ)
local notation "∂₃" => mvfderiv (I:=𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint
variable {e : AsymptoticEnd X} {L : ℝ} {y : E} {p : X}
    {ℓ : Λ} {u : ℝ} {v : E}

open scoped Develop.Instances RealInnerProductSpace
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "C" => e.toSmoothCoordinateChart
local notation "D" => fderiv ℝ
variable {T : Potentials d} {t : ℝ} {w : E} {c : SmoothCoordinateChart X}

namespace ParallelAxis

def scale (a : ℝ) (R : Potentials d) : Potentials d where
  u := fun x => a * R.u x
  Y := a • R.Y
  lapse := contMDiff_const.mul R.lapse
  shift := fun x => (contMDiffAt_const (c := a)).smul_section (R.shift x)

def sum (R T : Potentials d) : Potentials d where
  u := R.u + T.u
  Y := R.Y + T.Y
  lapse := R.lapse.add T.lapse
  shift := fun x => (R.shift x).add_section (T.shift x)

variable [T2Space X]

lemma scaled (H : ParallelAxis e R u v) (a : ℝ) : ParallelAxis e (scale a R) (a*u) (a • v) := by
  constructor
  · intro x
    change d.gradient (fun z => a * R.u z) x = -(shape d x (a • R.Y x))
    rw [d.gradient_const_mul a ((R.lapse x).mdifferentiableAt (by simp)),
      H.gradient,map_smul,smul_neg]
  · intro x z
    change d.connection (a • R.Y) x z = -((a * R.u x) • shape d x z)
    rw [d.connection.isCovariantDerivativeOnUniv.smul_const a
      ((R.shift x).mdifferentiableAt (by simp)),smul_apply,H.connection,smul_neg,mul_smul]
  · exact H.lapse.const_mul a
  · apply (H.shift.const_smul a).congr'
    filter_upwards with y
    simp only [scale,SmoothCoordinateChart.vectorInCoordinates,Pi.smul_apply,map_smul]

lemma plus (H : ParallelAxis e R u v) (J : ParallelAxis e T t w) :
    ParallelAxis e (sum R T) (u+t) (v+w) := by
  constructor
  · intro x
    change d.gradient (R.u + T.u) x = -(shape d x (R.Y x + T.Y x))
    rw [d.gradient_add ((R.lapse x).mdifferentiableAt (by simp))
      ((T.lapse x).mdifferentiableAt (by simp)),H.gradient,J.gradient,map_add,neg_add]
  · intro x z
    change d.connection (R.Y+T.Y) x z = -((R.u x+T.u x) • shape d x z)
    rw [d.connection.isCovariantDerivativeOnUniv.add ((R.shift x).mdifferentiableAt (by simp))
      ((T.shift x).mdifferentiableAt (by simp)),add_apply,H.connection,J.connection,add_smul,neg_add]
  · exact H.lapse.add J.lapse
  · apply (H.shift.add J.shift).congr'
    filter_upwards with y
    simp only [sum,SmoothCoordinateChart.vectorInCoordinates,Pi.add_apply,map_add]

end ParallelAxis

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
