import JSPPenrose.AMOuterCoframe
import JSPPenrose.BrayNullAtlas

/-! Closedness of the dual of every parallel axis, including the time covector. -/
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

lemma ParallelAxis.dual_symmetric (h : ParallelAxis e R u w)
    (c : SmoothCoordinateChart X) (y) (hy : y ∈ c.chart.target) (v w : E) :
    D (SmoothFlow.dual c d R.Y) y v w = D (SmoothFlow.dual c d R.Y) y w v := by
  rw [dual_derivative c d R.shift hy,dual_derivative c d R.shift hy,h.connection,h.connection,
    frame_symm c d hy w v,map_neg (d.metric.inner _),map_neg (d.metric.inner _),
    map_smul (d.metric.inner _),map_smul (d.metric.inner _),neg_apply,neg_apply,smul_apply,
    smul_apply,shape_pair,shape_pair,d.tensor_symmetric _ (c.inverseDifferential y v)]

namespace Coframe
variable (F : Coframe e d)

def betaChart (c : SmoothCoordinateChart X) (y : E) : Λ :=
  (F.beta (c.chart.symm y)).comp (c.inverseDifferential y)

lemma betaChart_eq (c : SmoothCoordinateChart X) {y} (hy : y ∈ c.chart.target) :
    F.betaChart c =ᶠ[𝓝 y] -(SmoothFlow.dual c d F.time.Y) := by
  filter_upwards [c.chart.open_target.mem_nhds hy] with z hz
  ext v
  rw [betaChart,comp_apply,F.beta_apply,Pi.neg_apply,neg_apply,dual_at c d F.time.Y hz]

lemma beta_regular (c : SmoothCoordinateChart X) (y) (hy : y ∈ c.chart.target) :
    ContDiffAt ℝ ∞ (F.betaChart c) y :=
  (dual_smooth c d F.time.shift hy).neg.congr_of_eventuallyEq (F.betaChart_eq c hy)

lemma beta_symmetric (c : SmoothCoordinateChart X) (y) (hy : y ∈ c.chart.target) (v w : E) :
    D (F.betaChart c) y v w = D (F.betaChart c) y w v := by
  rw [(F.betaChart_eq c hy).fderiv_eq,fderiv_neg]
  simp only [neg_apply,F.time_axis.dual_symmetric c y hy v w]

end Coframe

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
