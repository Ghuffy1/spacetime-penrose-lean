import JSPPenrose.NormalizeFlux
import Mathlib.MeasureTheory.Integral.Asymptotics
import JSPPenrose.OriginalCharges
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! An integrable weight for the transverse and longitudinal integrations by parts. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace NullEnd.Slab
open Asymptotics Module Bornology RestCorrection
open scoped RealInnerProductSpace
local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "𝓕" => cocompact SpatialPoint
local notation "D" => fderiv ℝ
variable {a b c w x y : E} {f g h : E → ℝ} {s t C : ℝ}
    {B : OrthonormalBasis I ℝ E}

def weight (B : OrthonormalBasis I ℝ E) (s : ℝ) (x : E) : ℝ :=
  (1 + ‖x‖) ^ (-s) / (1 + ‖⟪B 0,x⟫‖)

lemma coord_bound (B : OrthonormalBasis I ℝ E) (i : I) (x : E) :
    1 + ‖B.repr x i‖ ≤ 1 + ‖x‖ := by
  rw [OrthonormalBasis.repr_apply_apply]
  have h := (show ‖⟪B i,x⟫‖ ≤ ‖B i‖ * ‖x‖ from norm_inner_le_norm _ _)
  simpa only [B.norm_eq_one,one_mul] using add_le_add_right h 1

lemma weight_integrable (B : OrthonormalBasis I ℝ E) (hs : 2 < s) :
    Integrable (weight B s) := by
  let p := (s+1)/3
  have hp : 1 < p := by unfold p; linarith
  let j (y : ℝ) := (1 + ‖y‖) ^ (-p)
  have hi : Integrable j := integrable_one_add_norm (by simpa using hp)
  have ha : Integrable (fun y : I → ℝ => ∏ i, j (y i)) :=
    Integrable.fintype_prod (f := fun _ => j) (μ := fun _ => volume) (fun _ => hi)
  have hf := B.measurePreserving_repr.integrable_comp_of_integrable
    ((PiLp.volume_preserving_ofLp I).integrable_comp_of_integrable ha)
  refine hf.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold weight
    have h : Continuous (fun x : E => (1:ℝ) + ‖⟪B 0,x⟫‖) :=
      continuous_const.add (innerSL ℝ (B 0)).continuous.norm
    exact Measurable.div (by fun_prop) h.measurable
  filter_upwards with x
  change ‖weight B s x‖ ≤ ∏ i, j (B.repr x i)
  rw [weight,Real.norm_of_nonneg (by positivity)]
  have h₀ : (1 + ‖x‖) ^ (1-p) / (1 + ‖⟪B 0,x⟫‖) ≤ j (B.repr x 0) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) (coord_bound B 0 x) (sub_nonpos.mpr hp.le)
    rw [OrthonormalBasis.repr_apply_apply] at h
    refine le_trans (div_le_div_of_nonneg_right h (by positivity)) ?_
    unfold j
    rw [OrthonormalBasis.repr_apply_apply,sub_eq_add_neg,Real.rpow_add (by positivity),Real.rpow_one]
    exact le_of_eq (mul_div_cancel_left₀ _ (by positivity))
  have ht (i : I) : (1 + ‖x‖) ^ (-p) ≤ j (B.repr x i) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (coord_bound B i x) (by linarith)
  rw [show -s = 1-p + -p + -p by unfold p;ring,Real.rpow_add (by positivity),
    Real.rpow_add (by positivity),mul_div_right_comm,mul_div_right_comm,Fin.prod_univ_three]
  exact mul_le_mul (mul_le_mul h₀ (ht 1) (by positivity) (by unfold j; positivity))
    (ht 2) (by positivity) (by unfold j; positivity)

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
