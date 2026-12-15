import JSPPenrose.AMOuterNullRigidity

/-! Normalized Killing fields, spatial coframe, time covector and spatial part of the unit normal. -/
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

structure ParallelAxis (e : AsymptoticEnd X) (R : Potentials d) (u : ℝ) (w : E) : Prop where
  gradient : ∀ x, d.gradient R.u x = -(shape d x (R.Y x))
  connection : ∀ x v, d.connection R.Y x v = -(R.u x • shape d x v)
  lapse : Tendsto (R.u ∘ e.chart.symm) 𝓕 (𝓝 u)
  shift : Tendsto (e.toSmoothCoordinateChart.vectorInCoordinates R.Y) 𝓕 (𝓝 w)

structure Coframe (e : AsymptoticEnd X) (d : SmoothInitialData X) where
  time : Potentials d
  space : I → Potentials d
  positive : ∀ x, 0 < time.u x
  time_axis : ParallelAxis e time 1 0
  space_axis : ∀ i, ParallelAxis e (space i) 0 (spatialDirection i)
  time_unit : ∀ x, d.metric.inner x (time.Y x) (time.Y x) - time.u x * time.u x = -1
  orthogonal : ∀ x i,
    d.metric.inner x (time.Y x) ((space i).Y x) - time.u x * (space i).u x = 0
  unit_space : ∀ x i j, d.metric.inner x ((space i).Y x) ((space j).Y x) -
    (space i).u x * (space j).u x = if i = j then 1 else 0

namespace Coframe
variable (F : Coframe e d)

def alpha (x : X) : SpatialTangent x →L[ℝ] E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => d.metric.inner x ((F.space i).Y x)))

def beta (x : X) : SpatialTangent x →L[ℝ] ℝ := -d.metric.inner x (F.time.Y x)

def normal (x : X) : E := WithLp.toLp 2 (fun i => -(F.space i).u x)

lemma alpha_apply (v : SpatialTangent x) (i : I) :
    F.alpha x v i = d.metric.inner x ((F.space i).Y x) v := rfl

lemma beta_apply (v : SpatialTangent x) :
    F.beta x v = -d.metric.inner x (F.time.Y x) v := rfl

lemma normal_apply (x : X) (i : I) : F.normal x i = -(F.space i).u x := rfl

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
