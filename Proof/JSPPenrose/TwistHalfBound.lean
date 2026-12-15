import JSPPenrose.TwistHalfJet

/-! Quadratic vanishing measured in any transverse defining function of the half-space face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


namespace Robinson.Twist.Half
open ContinuousLinearMap

local notation "E" => SpatialPoint
local notation "U" => Set.range (𝓡∂ 3)
variable {p v : E} {f g : E → ℝ}

lemma distance_bound (hp : p 0 = 0) (hv : v 0 = 1)
    (h : ContDiffWithinAt ℝ 1 g U p) (hd : fderivWithin ℝ g U p v ≠ 0)
    (hz : ∀ᶠ z in 𝓝[U] p, z 0 = 0 → g z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝[U] p, ‖y - foot v y‖ ≤ C * |g y| := by
  let D := fderivWithin ℝ g U p
  have hD : 0 < |D v| := abs_pos.mpr hd
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr (by intro he; simp [he] at hv)
  let a := |D v| / (2*‖v‖)
  have ha : 0 < a := by unfold a; positivity
  have hc := h.continuousWithinAt_fderivWithin unique one_ne_zero (face_mem hp)
  have he : ∀ᶠ z in 𝓝[U] p, ‖fderivWithin ℝ g U z - D‖ < a := by
    simpa only [Metric.mem_ball,dist_eq_norm] using
      hc.tendsto.eventually (ball_mem_nhds _ ha)
  obtain ⟨S,hS,hs,hcv,hh⟩ := convex_small ((derivative h one_ne_zero).and he)
  refine ⟨a⁻¹,inv_pos.mpr ha,?_⟩
  have ht := approach hp hv
  filter_upwards [hS,ht.eventually hS,ht.eventually hz] with y hy hy' hz'
  have hh' := hcv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z h => (hh z h).1.mono hs) (fun z h => (hh z h).2.le) hy' hy
  rw [hz' (flat hv y),sub_zero] at hh'
  have hd' : ‖D (y - foot v y)‖ = 2 * a * ‖y - foot v y‖ := by
    rw [foot_diff,map_smul,norm_smul,norm_smul,Real.norm_eq_abs (D v)]
    unfold a
    field_simp
  have htri := norm_sub_le (g y) (g y - D (y - foot v y))
  rw [sub_sub_cancel,hd',Real.norm_eq_abs (g y)] at htri
  rw [← div_eq_inv_mul,le_div_iff₀ ha]
  linarith only [htri,hh']

lemma quadratic (hp : p 0 = 0) (hv : v 0 = 1) (h : ContDiffWithinAt ℝ 2 f U p)
    (hz : ∀ᶠ z in 𝓝[U] p, z 0 = 0 → f z = 0 ∧ fderivWithin ℝ f U z = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ y in 𝓝[U] p, |f y| ≤ B * ‖y - foot v y‖^2 := by
  have hd := h.fderivWithin_right (m := 1) unique (by norm_num) (face_mem hp)
  obtain ⟨K,t,ht,hk⟩ := hd.exists_lipschitzOnWith (𝓡∂ 3).convex_range
  obtain ⟨S,hS,hs,hcv,hh⟩ := convex_small ((derivative h (by norm_num)).and
    (show ∀ᶠ z in 𝓝[U] p, z ∈ t from ht))
  refine ⟨K+1,by positivity,?_⟩
  have ha := approach hp hv
  filter_upwards [hS,ha.eventually hS,ha.eventually hz] with y hy hy' hz'
  let s := S ∩ closedBall (foot v y) ‖y - foot v y‖
  have hc : Convex ℝ s := hcv.inter (convex_closedBall _ _)
  have hm (z) (h : z ∈ s) : ‖fderivWithin ℝ f U z‖ ≤ (K+1 : ℝ) * ‖y - foot v y‖ := by
    have hi := hk.norm_sub_le (hh z h.1).2 (hh _ hy').2
    rw [(hz' (flat hv y)).2,sub_zero] at hi
    exact hi.trans (mul_le_mul (by simp) (by simpa [mem_closedBall,dist_eq_norm] using h.2)
      (norm_nonneg _) (by positivity))
  have he := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z (h : z ∈ s) => (hh z h.1).1.mono (inter_subset_left.trans hs)) hm
    (show foot v y ∈ s from ⟨hy',mem_closedBall_self (norm_nonneg _)⟩)
    (show y ∈ s from ⟨hy,by simp [mem_closedBall,dist_eq_norm]⟩)
  rwa [(hz' (flat hv y)).1,sub_zero,Real.norm_eq_abs,mul_assoc,← sq] at he

theorem comparison (hp : p 0 = 0)
    (h : ContDiffWithinAt ℝ 1 g U p) (hd : fderivWithin ℝ g U p ≠ 0)
    (hz : ∀ᶠ z in 𝓝[U] p, z 0 = 0 → g z = 0)
    (hf : ContDiffWithinAt ℝ 2 f U p)
    (he : ∀ᶠ z in 𝓝[U] p, z 0 = 0 → f z = 0 ∧ fderivWithin ℝ f U z = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[U] p, |f z| ≤ C * g z ^ 2 := by
  obtain ⟨v,hv,hm⟩ := transverse hd
  obtain ⟨A,hA,hg⟩ := distance_bound hp hv h hm hz
  obtain ⟨B,hB,hf'⟩ := quadratic hp hv hf he
  refine ⟨B * A^2,by positivity,?_⟩
  filter_upwards [hg,hf'] with y hy hy'
  apply hy'.trans
  rw [mul_assoc,← sq_abs (g y),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hB.le

end Robinson.Twist.Half

end JSPPenrose.FixedProfileJet.ExhaustionData
