import JSPPenrose.AMOuterNullCurrent
import JSPPenrose.EndJetPhysicalLimit

/-! The electric and rotation one-forms in an arbitrary interior chart. -/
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

namespace Null

open scoped Develop.Instances
variable (c : SmoothCoordinateChart X)

def electricForm (R : Potentials d) (y : E) : Λ :=
  fderiv ℝ (R.u ∘ c.chart.symm) y + EndJet.tensorForm c d y (c.vectorInCoordinates R.Y y)

def twistForm (R : Potentials d) (y : E) : Develop.Form E :=
  alt (fderiv ℝ (SmoothFlow.dual c d R.Y) y)

lemma electric_at (R : Potentials d) (hy : y ∈ c.chart.target) (v : E) :
    electricForm c R y v =
      d.metric.inner (c.chart.symm y) (electric R (c.chart.symm y)) (c.inverseDifferential y v) := by
  rw [electricForm,add_apply,partial_scalar c hy ((R.lapse _).mdifferentiableAt (by simp)),
    EndJet.tensor_at,c.inverseDifferential_vectorInCoordinates R.Y hy,electric_pair]
  rfl

lemma rotation_at (H : Equations R) (hy : y ∈ c.chart.target) (v w : E) :
    twistForm c R y v w =
      2 * d.metric.inner (c.chart.symm y) (rotation R (c.chart.symm y)
        (c.inverseDifferential y v)) (c.inverseDifferential y w) := by
  rw [twistForm,alt,sub_apply,sub_apply,flip_apply,
    dual_derivative c d R.shift hy v w,dual_derivative c d R.shift hy w v,frame_symm c d hy w v]
  have h := H.skew (c.chart.symm y) (c.inverseDifferential y v) (c.inverseDifferential y w)
  rw [rotation_pair,rotation_pair,d.tensor_symmetric _ (c.inverseDifferential y w)] at h
  rw [rotation_pair]
  linarith only [h]

lemma undo (hx : x ∈ c.chart.source) (w : SpatialTangent x) :
    c.inverseDifferential (c.chart x) (push c x w) = w :=
  DFunLike.congr_fun (c.chart_differentiable.symm_comp_deriv hx) w

lemma electric_push (R : Potentials d) (hx : x ∈ c.chart.source) (w : SpatialTangent x) :
    electricForm c R (c.chart x) (push c x w) = d.metric.inner x (electric R x) w := by
  rw [electric_at c R (c.chart.map_source hx),undo c hx,c.chart.left_inv hx]

lemma lower_push (R : Potentials d) (hx : x ∈ c.chart.source) (w : SpatialTangent x) :
    SmoothFlow.dual c d R.Y (c.chart x) (push c x w) =
      d.metric.inner x (R.Y x) w := by
  rw [dual_at c d R.Y (c.chart.map_source hx),undo c hx,c.chart.left_inv hx]

lemma rotation_push (H : Equations R) (hx : x ∈ c.chart.source) (v w : SpatialTangent x) :
    twistForm c R (c.chart x) (push c x v) (push c x w) = 2 * d.metric.inner x (rotation R x v) w := by
  rw [rotation_at c H (c.chart.map_source hx),undo c hx,undo c hx,c.chart.left_inv hx]

end Null

end Robinson.Twist
end JSPPenrose.FixedProfileJet.ExhaustionData
