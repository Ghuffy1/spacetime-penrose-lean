import JSPPenrose.BrayHalfEnd

/-! Smooth extension of the radial foliation used at infinity. -/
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

local instance BrayHalfRadialMeas : MeasurableSpace M := borel M
local instance BrayHalfRadialBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


open scoped Classical

def extendEnd (c : SmoothCoordinateChart M) (a : ℝ)
    (g : SpatialPoint → ℝ) (x : M) : ℝ :=
  if x ∈ c.chart.source then g (c.chart x) else a

omit [T2Space M] in
theorem extendEnd_source (c : SmoothCoordinateChart M) (a : ℝ)
    (g : SpatialPoint → ℝ) (h : p ∈ c.chart.source) :
    extendEnd c a g =ᶠ[𝓝 p] g ∘ c.chart := by
  filter_upwards [c.chart.open_source.mem_nhds h] with x hx
  simp [extendEnd,hx]

omit [T2Space M] in
theorem extendEnd_smooth (c : SmoothCoordinateChart M) (a : ℝ)
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ ∞ g)
    (hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c r)
    (he : ∀ y, ‖y‖ ≤ r → g y = a) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (extendEnd c a g) := by
  intro x
  by_cases hx : x ∈ c.chart.source
  · exact (hg.contMDiff.contMDiffAt.comp x
      (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hx))).congr_of_eventuallyEq
        (extendEnd_source _ _ _ hx)
  apply (show ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (fun _ : M => a) x from
    contMDiffAt_const).congr_of_eventuallyEq
  filter_upwards [hout x hx] with y hy
  by_cases h : y ∈ c.chart.source
  · rw [extendEnd,ite_eq_left h]
    exact he _ (le_of_not_gt (fun ht => hy ⟨h,ht⟩))
  simp [extendEnd,h]

def radialHeight (t : ℝ) : ℝ := -t ^ (-(1/2:ℝ))

theorem radialHeight_lt (hr : 0 < r) (ht : r < R) : radialHeight r < radialHeight R :=
  neg_lt_neg (Real.rpow_lt_rpow_of_neg hr ht (by norm_num : -(1/2:ℝ) < 0))

def truncatedHeight (r : ℝ) (y : SpatialPoint) : ℝ :=
  radialHeight (r+1) + Real.smoothTransition (‖y‖-r) *
    (radialHeight ‖y‖ - radialHeight (r+1))

theorem truncated_low {y : SpatialPoint} (hy : ‖y‖ ≤ r) :
    truncatedHeight r y = radialHeight (r+1) := by
  rw [truncatedHeight,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hy),zero_mul,add_zero]

theorem truncated_high {y : SpatialPoint} (hy : r+1 ≤ ‖y‖) :
    truncatedHeight r y = radialHeight ‖y‖ := by
  rw [truncatedHeight,Real.smoothTransition.one_of_one_le (by linarith only [hy]),one_mul]
  ring

theorem truncated_bound (hr : 0 < r) {y : SpatialPoint} (hy : ‖y‖ ≤ r+1) :
    truncatedHeight r y ≤ radialHeight (r+1) := by
  by_cases h : ‖y‖ ≤ r
  · exact (truncated_low h).le
  have hl : radialHeight ‖y‖ ≤ radialHeight (r+1) :=
    neg_le_neg (Real.rpow_le_rpow_of_nonpos (hr.trans (not_le.mp h)) hy (by norm_num))
  exact add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (Real.smoothTransition.nonneg _) (sub_nonpos.mpr hl))

theorem truncated_smooth (hr : 0 < r) : ContDiff ℝ ∞ (truncatedHeight r) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : ‖y‖ < r
  · apply (show ContDiffAt ℝ ∞ (fun _ : SpatialPoint => radialHeight (r+1)) y from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
    exact truncated_low (le_of_lt hz)
  have hp := hr.trans_le (not_lt.mp hy)
  have hnm : ContDiffAt ℝ ∞ (fun z => ‖z‖) y := contDiffAt_norm ℝ (norm_pos_iff.mp hp)
  have hv : ContDiffAt ℝ ∞ (fun z => radialHeight ‖z‖) y :=
    ((Real.contDiffAt_rpow_const_of_ne hp.ne').comp _ hnm).neg
  exact contDiffAt_const.add ((Real.smoothTransition.contDiffAt.comp _
    (hnm.sub contDiffAt_const)).mul (hv.sub contDiffAt_const))

def foliation (c : SmoothCoordinateChart M) (r : ℝ) :=
  extendEnd c (radialHeight (r+1)) (truncatedHeight r)

omit [T2Space M] in
theorem foliation_source (h : p ∈ chartOuterTail c (r+1)) :
    foliation c r =ᶠ[𝓝 p] (fun z => -radial (1/2) z) ∘ c.chart := by
  filter_upwards [(tail_open c (r+1)).mem_nhds h] with y hy
  rw [foliation,extendEnd,ite_eq_left hy.1,truncated_high hy.2.le]
  rfl

omit [T2Space M] in
theorem foliation_superlevel (hr : 0 < r) (hp : radialHeight (r+2) ≤ foliation c r p) :
    p ∈ chartOuterTail c (r+1) := by
  have hh := (radialHeight_lt (show 0 < r+1 by linarith) (show r+1 < r+2 by linarith)).trans_le hp
  unfold foliation extendEnd at hh
  split at hh
  · rename_i h
    exact ⟨h,lt_of_not_ge (fun hn => hh.not_ge (truncated_bound hr hn))⟩
  exact False.elim (lt_irrefl _ hh)

end Diffuse

end JSPPenrose.BrayHalf

