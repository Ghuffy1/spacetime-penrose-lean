import JSPPenrose.BrayHalfPad

/-! Regularity and a fixed energy cost for the core padding. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000

open scoped ContDiff
namespace Diffuse

variable {v : Profile} {R ε : ℝ}

def padDensity (R : ℝ) (z : SpatialPoint) : ℝ := ‖fderiv ℝ (guard R) z‖ ^ 2

theorem padDensity_integrable (hR : 0 < R) : Integrable (padDensity R) := by
  have hc := (guard_smooth hR).continuous_fderiv (by simp)
  have hk := (guard_compact R).fderiv (𝕜:=ℝ)
  have h : Continuous (padDensity R) := hc.norm.pow 2
  apply h.integrable_of_hasCompactSupport
  apply hk.of_isClosed_subset (isClosed_tsupport _)
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (by simp [padDensity,image_eq_zero_of_notMem_tsupport hn])

def padCost (R ε : ℝ) : ℝ :=
  (4 * (1 + ε⁻¹) * ∫ z, padDensity R z) / (4*Real.pi)

theorem padCost_nonneg (R : ℝ) (hε : 0 < ε) : 0 ≤ padCost R ε :=
  div_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)) (by positivity)

theorem pad_smooth (hR : 0 < R)
    (hv : ∀ z : SpatialPoint, R < ‖z‖ → ContDiffAt ℝ ∞ v z) :
    ContDiff ℝ ∞ (padded (guard R) v) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < R+1
  · apply (show ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (1:ℝ)) z from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    simp [padded,guard_one (le_of_lt hy)]
  exact contDiffAt_const.sub ((contDiffAt_const.sub
    ((guard_smooth hR).contDiffAt.pow 2)).mul (hv z ((lt_add_one _).trans_le (not_lt.mp hz))))

theorem pad_out (R : ℝ) (v : Profile) :
    padded (guard R) v =ᶠ[cocompact SpatialPoint] (fun z => 1-v z) := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (R+1+1))]
    with z hz
  simp [padded,guard_zero hz]

theorem pad_decay (R : ℝ) (hv : Tendsto v (cocompact SpatialPoint) (𝓝 1)) :
    Tendsto (padded (guard R) v) (cocompact SpatialPoint) (𝓝 0) := by
  have ht := hv.const_sub 1
  rw [sub_self] at ht
  exact ht.congr' (pad_out R v).symm

theorem pad_gradient (hR : 0 < R)
    (hv : ∀ z : SpatialPoint, R < ‖z‖ → ContDiffAt ℝ ∞ v z)
    (hb : ∀ᶠ z in cocompact SpatialPoint, ‖fderiv ℝ v z‖ ≤ 1) :
    ∃ K : ℝ, ∀ z, ‖fderiv ℝ (padded (guard R) v) z‖ ≤ K := by
  have h : ∀ᶠ z in cocompact SpatialPoint, ‖fderiv ℝ (padded (guard R) v) z‖ ≤ 1 := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (R+1+1)),hb]
      with z hz hz'
    have he : padded (guard R) v =ᶠ[𝓝 z] (fun y => 1-v y) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      simp [padded,guard_zero (le_of_lt hy)]
    have hp : R < ‖z‖ := by change R+1+1 < ‖z‖ at hz; linarith only [hz]
    rw [he.fderiv_eq,fderiv_fun_sub (differentiableAt_const _)
      ((hv _ hp).differentiableAt (by simp)),fderiv_const_apply,zero_sub,norm_neg]
    exact hz'
  obtain ⟨K,hK,ho⟩ := mem_cocompact.mp h
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn
    ((pad_smooth hR hv).continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 1,fun z => ?_⟩
  by_cases hz : z ∈ K
  · exact (hC z hz).trans (le_max_left _ _)
  exact (show ‖fderiv ℝ (padded (guard R) v) z‖ ≤ 1 from ho hz).trans (le_max_right _ _)
end Diffuse

end JSPPenrose.BrayHalf

