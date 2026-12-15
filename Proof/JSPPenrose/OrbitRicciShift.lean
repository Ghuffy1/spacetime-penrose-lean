import JSPPenrose.OrbitVolume
import JSPPenrose.OrbitAlgebra

/-! Weighted divergence of the symmetric change tensor and both first-order cross terms. -/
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


def K (d : SmoothInitialData X) (V W : SpatialVectorField X) (x : X) :=
  d.secondFundamentalForm x (V x) (W x)

def field (R : Potentials d) (V W : SpatialVectorField X) : SpatialVectorField X :=
  (-K d V W) • T R + (-B R V W) • F R

lemma K_reg (d : SmoothInitialData X) (hv : FieldAt V x) (hw : FieldAt W x) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (K d V W) x :=
  tensorEvaluation_smoothAt d.tensor_smooth.contMDiffAt hv hw

lemma K_derivative (d : SmoothInitialData X) (hv : FieldAt V x) (hw : FieldAt W x)
    (v : SpatialTangent x) :
    δ (K d V W) x v =
      d.secondFundamentalDerivative x v (V x) (W x) +
      d.secondFundamentalForm x (W x) (d.connection V x v) +
      d.secondFundamentalForm x (V x) (d.connection W x v) := by
  have h := d.secondFundamentalDerivative_apply v (hv.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))
  unfold tensorDerivativeOnFields at h
  rw [d.tensor_symmetric x (d.connection V x v) (W x)] at h
  unfold K
  linarith only [h]

lemma field_eq (R : Potentials d) (V W : SpatialVectorField X) (x : X) :
    field R V W x = D R x (V x) (W x) := by
  change (-K d V W x) • T R x + (-B R V W x) • F R x = _
  rw [D_eval,neg_smul,neg_smul,sub_eq_add_neg]
  rfl

variable (H : Timelike R)
include H

lemma field_reg (hv : FieldAt V x) (hw : FieldAt W x) : FieldAt (field R V W) x :=
  ((K_reg d hv hw).neg.smul_section (T_reg H x)).add_section
    ((B_reg H hv hw).neg.smul_section (F_reg H x))

lemma div_field (hv : FieldAt V x) (hw : FieldAt W x) :
    weighted d R.u (field R V W) x =
      tau d x * d.secondFundamentalForm x (V x) (W x) -
      d.secondFundamentalDerivative x (T R x) (V x) (W x) - P R x (V x) (W x) +
      tr ((D R x (W x)).comp (d.connection V x)) +
      tr ((D R x (V x)).comp (d.connection W x)) := by
  have hk := K_reg d hv hw
  have hb := B_reg H hv hw
  have ht : weighted d R.u (T R) x = -tau d x := div_T H x
  have hf : weighted d R.u (F R) x = 0 := div_F H x
  have hk' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (-K d V W) x := hk.neg
  have hb' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (-B R V W) x := hb.neg
  rw [field,weighted_add d R.u (hk'.smul_section (T_reg H x)) (hb'.smul_section (F_reg H x)),
    weighted_smul d R.u hk' (T_reg H x),weighted_smul d R.u hb' (F_reg H x),
    ht,hf,mvfderiv_neg,mvfderiv_neg,neg_apply,neg_apply,Pi.neg_apply,
    K_derivative d hv hw,B_action H hv hw,trace_action,trace_action,K]
  ring

lemma shifted_div (hv : FieldAt V x) (hw : ∀ᶠ y in 𝓝 x, FieldAt W y) :
    weighted (metric H) (L R) ((metric H).covariantDerivative V W) x =
      weighted d R.u (d.covariantDerivative V W) x + weighted d R.u (field R V W) x := by
  have hz := hw.self_of_nhds
  have hh : FieldAt ((metric H).covariantDerivative V W) x :=
    (metric H).connection_apply_smooth hv hz
  have hg : FieldAt (d.covariantDerivative V W) x := d.connection_apply_smooth hv hz
  rw [div_equal H hh,← weighted_add d R.u hg (field_reg H hv hz)]
  apply weighted_congr d R.u hh (hg.add_section (field_reg H hv hz))
  filter_upwards [hw] with y hy
  exact (connection H hy (V y)).trans (by rw [Pi.add_apply,field_eq]; rfl)

end Robinson.Orbit
end JSPPenrose.FixedProfileJet.ExhaustionData
