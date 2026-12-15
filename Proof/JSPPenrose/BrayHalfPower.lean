import JSPPenrose.BrayHalfUpperWall
import JSPPenrose.RegularizedExteriorBarrier

/-! A positive smooth extension of a power of the radius, superharmonic in the tail. -/
noncomputable section
namespace JSPPenrose.BrayHalf
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D : SmoothInitialData M} {Ω : Set M} {f : M → ℝ}

local instance BrayHalfPowerMeas : MeasurableSpace M := borel M
local instance BrayHalfPowerBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}

namespace Capacity
open SmoothPositivePartApproximation

variable {W K L : Set M} {g h : M → ℝ} {a t δ : ℝ}


omit [T2Space M] in
theorem escape (he : EndOfHalf Ω c) (hk : IsCompact K) :
    ∃ R : ℝ, K ⊆ interior (chartOuterTail c R)ᶜ := by
  obtain ⟨r,hr⟩ := he.proper
  apply hk.elim_directed_cover (fun R : ℝ => interior (chartOuterTail c R)ᶜ)
    (fun _ => isOpen_interior)
  · intro x _
    by_cases hx : x ∈ c.chart.source
    · refine mem_iUnion.mpr ⟨‖c.chart x‖+1,mem_interior_iff_mem_nhds.mpr ?_⟩
      filter_upwards [(c.chart.continuousAt hx).norm.eventually
        (gt_mem_nhds (lt_add_one ‖c.chart x‖))] with y hy ht
      exact (le_of_lt hy).not_gt ht.2
    exact mem_iUnion.mpr ⟨r,mem_interior_iff_mem_nhds.mpr (hr x hx)⟩
  exact fun L R => ⟨max L R,interior_mono (compl_subset_compl.mpr (tail_mono c (le_max_left _ _))),
    interior_mono (compl_subset_compl.mpr (tail_mono c (le_max_right _ _)))⟩

def clippedPower (q r : ℝ) (y : SpatialPoint) : ℝ :=
  (r+1) ^ (-q) + Real.smoothTransition (‖y‖-r) * (‖y‖ ^ (-q) - (r+1)^(-q))

theorem power_low {y : SpatialPoint} (hy : ‖y‖ ≤ r) :
    clippedPower q r y = (r+1)^(-q) := by
  rw [clippedPower,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy),zero_mul,add_zero]

theorem power_high {y : SpatialPoint} (hy : r+1 ≤ ‖y‖) :
    clippedPower q r y = radial q y := by
  rw [clippedPower,Real.smoothTransition.one_of_one_le (by linarith only [hy]),one_mul]
  change _ = ‖y‖ ^ (-q)
  ring

theorem power_bound (hq : 0 < q) (hr : 0 < r) {y : SpatialPoint} (hy : ‖y‖ ≤ r+1) :
    (r+1)^(-q) ≤ clippedPower q r y := by
  by_cases h : ‖y‖ ≤ r
  · exact (power_low h).ge
  have hl := Real.rpow_le_rpow_of_nonpos (hr.trans (not_le.mp h)) hy (neg_nonpos.mpr hq.le)
  exact le_add_of_nonneg_right
    (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hl))

theorem power_smooth (q : ℝ) (hr : 0 < r) : ContDiff ℝ ∞ (clippedPower q r) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < r
  · apply (show ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (r+1)^(-q)) y from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact power_low (le_of_lt hz)
  have hp := hr.trans_le (not_lt.mp hy)
  have hnm : ContDiffAt ℝ ∞ (fun z => ‖z‖) y := contDiffAt_norm ℝ (norm_pos_iff.mp hp)
  have hv : ContDiffAt ℝ ∞ (fun z => ‖z‖ ^ (-q)) y :=
    (Real.contDiffAt_rpow_const_of_ne hp.ne').comp _ hnm
  exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp _
    (hnm.sub contDiffAt_const)).mul (hv.sub contDiffAt_const))

def power (c : SmoothCoordinateChart M) (q r : ℝ) :=
  extendEnd c ((r+1)^(-q)) (clippedPower q r)

omit [T2Space M] in
theorem power_source (h : p ∈ chartOuterTail c (r+1)) (q : ℝ) :
    power c q r =ᶠ[𝓝 p] radial q ∘ c.chart := by
  filter_upwards [(tail_open c (r+1)).mem_nhds h] with y hy
  rw [power,extendEnd,ite_eq_left hy.1,power_high hy.2.le,comp_apply]

omit [T2Space M] in
theorem power_out (hq : 0 < q) (hr : 0 < r) (h : p ∉ chartOuterTail c (r+1)) :
    (r+1)^(-q) ≤ power c q r p := by
  unfold power extendEnd
  split
  · rename_i hc
    exact power_bound hq hr (le_of_not_gt fun he => h ⟨hc,he⟩)
  exact le_rfl

omit [T2Space M] in
theorem power_pos (hq : 0 < q) (hr : 0 < r) (x : M) :
    0 < power c q r x := by
  by_cases hx : x ∈ chartOuterTail c (r+1)
  · rw [(power_source hx q).eq_of_nhds,comp_apply]
    exact radial_pos _ ((show 0 < r+1 by positivity).trans hx.2)
  exact lt_of_lt_of_le (by positivity) (power_out hq hr hx)

omit [T2Space M] in
theorem power_laplacian (D : SmoothInitialData M) (hq : 0 < q)
    (hr : 0 < r) (hp : p ∈ chartOuterTail c (r+1))
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (power c q r))
    (hc : radialCondition q (c.metricInCoordinates D) (c.chart p)) :
    D.laplacian (power c q r) p < 0 := by
  have hn := (show 0 < r+1 by positivity).trans hp.2
  have ht := c.chart.map_source hp.1
  have he : power c q r ∘ c.chart.symm =ᶠ[𝓝 (c.chart p)] radial q := by
    have hv : c.chart.symm (c.chart p) ∈ chartOuterTail c (r+1) := by
      rwa [c.chart.left_inv hp.1]
    filter_upwards [(c.chart.continuousAt_symm ht).eventually (power_source hv q),
      c.chart.open_target.mem_nhds ht] with z hz hz'
    rw [comp_apply,hz,comp_apply,c.chart.right_inv hz']
  have hl := c.laplacian_eq_coordinates D _ hf ht
  rw [c.chart.left_inv hp.1,coordinateLaplacian_congr_of_eventuallyEq _ he] at hl
  rw [hl]
  change (∑ i, ∑ j, (c.metricInCoordinates D (c.chart p))⁻¹ i j *
    coordinateHessian (c.metricInCoordinates D) (radial q) (c.chart p) i j) < 0
  rw [← covL_eq (A:=fun x => (c.metricInCoordinates D x)⁻¹),radial_covL _ _ _ hn]
  exact mul_neg_of_pos_of_neg (mul_pos hq (radial_pos _ hn)) hc.1

end Capacity
end Diffuse

end JSPPenrose.BrayHalf

