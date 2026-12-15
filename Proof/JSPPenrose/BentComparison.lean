import JSPPenrose.BentSplice

/-! Uniform metric comparison through the full end, including its spherical part. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {R B η c m : ℝ} {S : Set FirstData} {G K : Field} {g k : TensorField} {x : E}

theorem static_comparison (hm : 0 < m) (z v : E) :
    ‖v‖^2 ≤ normForm (staticMetric m z) v := by
  have hp : 0 ≤ potentialAt m ‖z‖ := by unfold potentialAt; positivity
  have ht : 1 ≤ staticFactor (potentialAt m ‖z‖) := one_le_pow₀ (by linarith)
  have he : normForm (staticMetric m z) v =
      staticFactor (potentialAt m ‖z‖) * normForm 1 v := by
    simp only [normForm,staticMetric,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
  rw [he,flat_norm_form]
  exact le_mul_of_one_le_left (sq_nonneg _) ht

theorem static_positive (hm : 0 < m) (z : E) : (staticMetric m z).PosDef := by
  have hp : 0 ≤ potentialAt m ‖z‖ := by unfold potentialAt; positivity
  exact Matrix.PosDef.one.smul (by unfold staticFactor; positivity)

theorem BentSplice.comparison (hs : BentSplice g k m B R η S G K)
    (hr : 0 < R) (hm : 0 < m) (hf : PositiveFamily S) (hp : 0 < c)
    (hc : ∀ d ∈ S, ∀ v : E, c * ‖v‖^2 ≤ normForm d.1 v)
    (hg : firstData R g k x ∈ flatFamily) (hx : R/2 < ‖x‖) :
    (toTensor G x).PosDef ∧ ∀ v : E, (min c 1)/2 * normForm (g x) v ≤
      normForm (toTensor G x) v := by
  have hv (v : E) : normForm (g x) v ≤ 2 * ‖v‖^2 := (flat_comparison hg v).2
  by_cases ht : ‖x‖ ≤ (B+2)*R
  · have hd := hs.control x hx ht
    refine ⟨hf.positive _ hd,fun v => ?_⟩
    have hu : c * ‖v‖^2 ≤ normForm (toTensor G x) v := hc _ hd v
    nlinarith only [hu,mul_le_mul_of_nonneg_right (min_le_left c 1) (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_left (hv v) (le_min hp.le zero_le_one)]
  rw [(hs.outer x (by linarith)).1]
  refine ⟨static_positive hm x,fun v => ?_⟩
  nlinarith only [static_comparison hm x v,
    mul_le_mul_of_nonneg_right (min_le_right c 1) (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_left (hv v) (le_min hp.le zero_le_one)]

end JSPPenrose.RestCorrection
