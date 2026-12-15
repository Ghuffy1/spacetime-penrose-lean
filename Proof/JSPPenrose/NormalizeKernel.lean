import JSPPenrose.MeanCoulomb

/-! A nonnegative radial flux kernel supported at large radii with total mass four pi. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


def cap (L : ℝ) (x : E) := 1 - rise L ‖x‖

def kernel (L : ℝ) (x : E) := -D (cap L) x (Mean.force 1 x)

lemma cap_test (hL : 0 < L) : FlatTest (cap L) L 1 := by
  have hz (y : E) (hy : ‖y‖ < L) : cap L y = 1 := by
    rw [cap,(rise_zero hL hy).self_of_nhds,sub_zero]
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0:E) hL] with y hy using hz _ (by simpa using hy)
    exact contDiffAt_const.sub ((rise_smooth L).contDiffAt.comp x (contDiffAt_norm ℝ hx))
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) (2*L))
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    by_contra! hn
    exact hx (by rw [cap,(rise_one hL hn).self_of_nhds,sub_self])
  exact hz

lemma cap_derivative (hp : 0 < ‖x‖) (L : ℝ) (v : E) :
    D (cap L) x v = -(deriv (rise L) ‖x‖ * (‖x‖⁻¹ * ⟪x,v⟫)) := by
  have h := (((rise_smooth L).differentiable (by simp) ‖x‖).hasDerivAt.comp_hasFDerivAt
    x (radius_diff hp)).const_sub 1
  rw [show cap L = fun z : E => 1 - (rise L ∘ norm) z from rfl,h.fderiv,neg_apply]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]

lemma vanish (hL : 0 < L) (hx : ‖x‖ < L) : kernel L x = 0 := by
  rw [kernel,(cap_test hL).flat_zero hx,zero_apply,neg_zero]

lemma radial_formula (hx : 3 < ‖x‖) (L : ℝ) :
    kernel L x = deriv (rise L) ‖x‖ / ‖x‖^2 := by
  have hp : 0 < ‖x‖ := by linarith
  rw [kernel,cap_derivative hp,neg_neg,Mean.force,one_smul,real_inner_smul_right,
    real_inner_self_eq_norm_sq,RestCorrection.weight,coulomb_value hx.le]
  field_simp

lemma nonnegative (hL : 4 ≤ L) (x : E) : 0 ≤ kernel L x := by
  have hp : 0 < L := by linarith
  rcases lt_or_ge ‖x‖ L with hx|hx
  · rw [vanish hp hx]
  have hm : Monotone (rise L) := fun a b h =>
    Real.smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right h hp.le) 1)
  rw [radial_formula (show 3 < ‖x‖ by linarith)]
  exact div_nonneg hm.deriv_nonneg (sq_nonneg _)

lemma integrable_kernel (hp : 0 < L) : Integrable (kernel L) := by
  have h := cap_test hp
  apply (((h.smooth.continuous_fderiv (by simp)).clm_apply
    (force_smooth 1).continuous).neg).integrable_of_hasCompactSupport
  apply (h.compact.fderiv ℝ).mono'
  intro z hz
  by_contra hn
  apply hz
  simp only [Pi.neg_apply,image_eq_zero_of_notMem_tsupport hn,zero_apply,neg_zero]

lemma kernel_mass : ∀ᶠ L in atTop, (∫ z, kernel L z) = 4 * Real.pi := by
  obtain ⟨r,_,h⟩ := force_flux 1
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop r] with L hp hr
  have ht := cap_test hp
  have he := h (cap L) 1 ⟨ht.smooth,ht.compact,fun z hz => ht.flat z (hz.trans_le hr)⟩
  unfold kernel
  rw [integral_neg,he]
  ring

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
