import JSPPenrose.NullSlabWeight

/-! The decay required for a slab boundary term to have an integrable majorant. -/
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

def Drops (s : ℝ) (f : E → ℝ) : Prop := f =O[𝓕] (fun x => ‖x‖ ^ (-s))

lemma larger_weight (hs : 0 ≤ s) :
    (fun x : E => ‖x‖ ^ (-s)) =O[𝓕] (fun x => (1+‖x‖) ^ (-s)) := by
  apply IsBigO.of_bound ((2:ℝ)^s)
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop 1)] with x hx
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    Real.rpow_neg (by positivity),Real.rpow_neg (by positivity),← div_eq_mul_inv,inv_eq_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← Real.mul_rpow (by positivity) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

lemma weight_cont (B : OrthonormalBasis I ℝ E) (s : ℝ) : Continuous (weight B s) := by
  have ha : Continuous (fun x : E => (1:ℝ) + ‖⟪B 0,x⟫‖) :=
    continuous_const.add (innerSL ℝ (B 0)).continuous.norm
  have hb : Continuous (fun x : E => (1:ℝ) + ‖x‖) := continuous_const.add continuous_norm
  exact (hb.rpow_const (fun x => Or.inl (by dsimp; positivity))).div ha
    (fun x => by dsimp; positivity)

lemma weight_pos (B : OrthonormalBasis I ℝ E) (s : ℝ) (x : E) : 0 < weight B s x := by
  unfold weight
  positivity

lemma majorant (hf : Continuous f) (hd : Drops s f) (hs : 0 ≤ s) (ht : 2 < s+t)
    (B : OrthonormalBasis I ℝ E) :
    Integrable (fun x => ‖f x‖ * weight B t x) := by
  refine (hf.norm.mul (weight_cont B t)).locallyIntegrable.integrable_of_isBigO_cocompact
    ?_ ((weight_integrable B ht).integrableAtFilter _)
  have h := (IsBigO.norm_left (IsBigO.trans hd (larger_weight hs))).mul
    (isBigO_refl (weight B t) 𝓕)
  have he : (fun x => (1+‖x‖) ^ (-s) * weight B t x) = weight B (s+t) := by
    funext x
    rw [weight,weight,← mul_div_assoc,neg_add,Real.rpow_add (by positivity)]
  rw [he] at h
  exact h

end NullEnd.Slab

end JSPPenrose.FixedProfileJet.ExhaustionData
