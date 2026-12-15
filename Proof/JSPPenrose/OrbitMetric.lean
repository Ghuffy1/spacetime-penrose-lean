import JSPPenrose.OrbitTensor
import JSPPenrose.OrbitTrace

/-! The positive smooth orbit metric and its two distinguished duals. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Orbit
open Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "δ" => mvfderiv (I := 𝓡∂ 3)


def form (R : Potentials d) : IntrinsicTensorField X := fun x =>
  d.metric.inner x + scale R x • (a R x).smulRight (a R x)

lemma form_apply (R : Potentials d) (v w : SpatialTangent x) :
    form R x v w = d.metric.inner x v w + scale R x * a R x v * a R x w := by
  rw [form,add_apply,add_apply,smul_apply,smul_apply,smulRight_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,mul_assoc]

variable (H : Timelike R)
include H

lemma form_reg : TensorRegular (form R) := by
  apply tensor_of_eval
  intro x V W hv hw
  simp only [form_apply]
  exact (pair_local d hv hw).add (((scale_reg H x).mul (pair_local d (T_reg H x) hv)).mul
    (pair_local d (T_reg H x) hw))

lemma dominates (v : SpatialTangent x) : d.metric.inner x v v ≤ form R x v v := by
  rw [form_apply]
  exact le_add_of_nonneg_right (by rw [mul_assoc,← sq]; exact mul_nonneg (scale_pos H x).le (sq_nonneg _))

omit H in
def metric (H : Timelike R) : SmoothInitialData X :=
  { d with metric := {
    inner := form R
    symm := by
      intro x v w
      rw [form_apply,form_apply,d.metric.symm x v]
      ring
    pos := fun x v hv => (d.metric.pos x v hv).trans_le (dominates H v)
    isVonNBounded := fun x => (d.metric.isVonNBounded x).subset
      (fun v h => (dominates H v).trans_lt h)
    contMDiff := form_reg H } }

lemma orbit_pair (v w : SpatialTangent x) :
    (metric H).metric.inner x v w =
    d.metric.inner x v w + scale R x * a R x v * a R x w := form_apply _ _ _

lemma shift_pair (v : SpatialTangent x) :
    (metric H).metric.inner x (T R x) v = scale R x * a R x v := by
  rw [orbit_pair]
  change a R x v + _ = _
  linear_combination -a R x v * length H x

lemma force_pair (v : SpatialTangent x) :
    (metric H).metric.inner x (F R x) v = f R x v := by
  rw [orbit_pair,f,add_apply,smul_apply,smul_eq_mul]
  have he : a R x (F R x) = j R x := d.metric.symm x _ _
  rw [he]
  rfl

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
