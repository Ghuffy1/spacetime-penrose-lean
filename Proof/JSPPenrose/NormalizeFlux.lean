import JSPPenrose.NormalizeKernel

/-! Extract the spherical flux from an annular test without any growth assumptions on a compact core. -/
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


variable {V : E → E}

def surface (V : E → E) (z : E) := ‖z‖ * ⟪z,V z⟫

def flux (V : E → E) (L : ℝ) := ∫ z, -D (cap L) z (V z)

lemma far (f : E → Prop) (h : ∀ᶠ z in 𝓕, f z) :
    ∀ᶠ L : ℝ in atTop, ∀ z, L ≤ ‖z‖ → f z := by
  obtain ⟨K,hK,hc⟩ := mem_cocompact.mp h
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  filter_upwards [eventually_gt_atTop M] with L hL z hz
  exact hc (show z ∈ Kᶜ from fun h => (hL.trans_le hz).not_ge (hM z h))

lemma supported (hc : ∀ z, L ≤ ‖z‖ → ContinuousAt V z) (hL : 0 < L) :
    Integrable (fun z => -D (cap L) z (V z)) := by
  have h := cap_test hL
  have hr : Continuous (fun z => -D (cap L) z (V z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    rcases lt_or_ge ‖z‖ L with hz|hz
    · refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hz)] with y hy
      simp only [h.flat_zero hy,zero_apply,neg_zero]
    exact ((h.smooth.continuous_fderiv (by simp)).continuousAt.clm_apply (hc z hz)).neg
  apply hr.integrable_of_hasCompactSupport
  apply (h.compact.fderiv ℝ).mono'
  intro z hz
  by_contra hn
  apply hz
  simp only [image_eq_zero_of_notMem_tsupport hn,zero_apply,neg_zero]

lemma identity (hL : 4 ≤ L) (V : E → E) (z : E) :
    -D (cap L) z (V z) = kernel L z * surface V z := by
  rcases lt_or_ge ‖z‖ L with hz|hz
  · have hp : 0 < L := by linarith
    rw [(cap_test hp).flat_zero hz,vanish hp hz,zero_apply,zero_mul,neg_zero]
  have hp : 0 < ‖z‖ := by linarith
  rw [cap_derivative hp,neg_neg,radial_formula (by linarith : 3 < ‖z‖),surface]
  field_simp

lemma flux_limit (hc : ∀ᶠ z in 𝓕, ContinuousAt V z)
    (hs : Tendsto (surface V) 𝓕 (𝓝 c)) :
    Tendsto (flux V) atTop (𝓝 (4 * Real.pi * c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε / (8 * Real.pi)
  have hd : 0 < δ := by unfold δ; positivity
  have h := far _ (Metric.tendsto_nhds.mp hs δ hd)
  filter_upwards [far _ hc,h,kernel_mass,eventually_ge_atTop (4:ℝ)] with L hC ht hm hL
  have hp : 0 < L := by linarith
  have hi := supported hC hp
  have hk := integrable_kernel hp
  have hj := hk.mul_const c
  have hb (z : E) :
      ‖-D (cap L) z (V z) - kernel L z * c‖ ≤ kernel L z * δ := by
    rw [identity hL,← mul_sub,norm_mul,Real.norm_of_nonneg (nonnegative hL _)]
    rcases lt_or_ge ‖z‖ L with hz|hz
    · rw [vanish hp hz,zero_mul,zero_mul]
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (ht _ hz).le (nonnegative hL _)
  rw [dist_eq_norm,flux,← hm,← integral_mul_const,← integral_sub hi hj]
  have hq := (norm_integral_le_integral_norm _).trans
    (integral_mono (hi.sub hj).norm (hk.mul_const δ) hb)
  refine hq.trans_lt ?_
  rw [integral_mul_const,hm,show 4 * Real.pi * δ = ε / 2 by
    unfold δ
    field_simp
    norm_num]
  linarith

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
