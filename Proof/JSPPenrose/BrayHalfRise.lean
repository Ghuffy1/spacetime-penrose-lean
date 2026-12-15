import JSPPenrose.BrayHalfCompare

/-! Smooth radial cutoffs with controlled support on one end. -/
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

local instance BrayHalfRiseMeas : MeasurableSpace M := borel M
local instance BrayHalfRiseBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {t : ℝ}

def rise (r t s : ℝ) : ℝ := Real.smoothTransition ((s-r)/t)

theorem rise_smooth (r t : ℝ) : ContDiff ℝ ∞ (rise r t) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem rise_low (ht : 0 < t) {s : ℝ} (hs : s ≤ r) : rise r t s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) ht.le)

theorem rise_high (ht : 0 < t) {s : ℝ} (hs : r+t ≤ s) : rise r t s = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div ht).mpr (by linarith only [hs]))

theorem rise_radial_smooth (hr : 0 < r) (ht : 0 < t) :
    ContDiff ℝ ∞ (fun z : SpatialPoint => rise r t ‖z‖) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < r
  · apply (show ContDiffAt ℝ ∞ (fun _ : SpatialPoint => (0:ℝ)) z from
      contDiffAt_const).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    exact rise_low ht (le_of_lt hy)
  have hp := hr.trans_le (not_lt.mp hz)
  exact (rise_smooth r t).contDiffAt.comp _ (contDiffAt_norm ℝ (norm_pos_iff.mp hp))

def radialTest (c : SmoothCoordinateChart M) (r t : ℝ) :=
  extendEnd c 0 (fun z => rise r t ‖z‖)

omit [T2Space M] in
theorem radialTest_zero (ht : 0 < t) (hp : p ∉ chartOuterTail c r) :
    radialTest c r t p = 0 := by
  by_cases hx : p ∈ c.chart.source
  · rw [radialTest,(extendEnd_source _ _ _ hx).eq_of_nhds,comp_apply]
    exact rise_low ht (le_of_not_gt fun h => hp ⟨hx,h⟩)
  simp [radialTest,extendEnd,hx]

omit [T2Space M] in
theorem radialTest_one (ht : 0 < t) (hp : p ∈ chartOuterTail c (r+t)) :
    radialTest c r t p = 1 := by
  rw [radialTest,(extendEnd_source _ _ _ hp.1).eq_of_nhds,comp_apply]
  exact rise_high ht hp.2.le

omit [T2Space M] in
theorem radialTest_support (hr : R < r) (ht : 0 < t)
    (hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R) :
    tsupport (radialTest c r t) ⊆ chartOuterTail c R := by
  intro x hx
  by_contra hn
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  by_cases hs : x ∈ c.chart.source
  · have h : ‖c.chart x‖ < r := (le_of_not_gt (fun hh => hn ⟨hs,hh⟩)).trans_lt hr
    filter_upwards [(c.chart.continuousAt hs).norm.eventually_lt_const h] with y hy
    exact radialTest_zero ht fun h' => hy.not_ge h'.2.le
  filter_upwards [hout x hs] with y hy
  exact radialTest_zero ht (fun h' => hy (tail_mono c hr.le h'))

omit [T2Space M] in
theorem radialTest_transition (h : EndOfHalf Ω c) (ho : chartOuterTail c R ⊆ Ω)
    (hout : ∀ x ∉ c.chart.source, ∀ᶠ y in 𝓝 x, y ∉ chartOuterTail c R)
    (hR : 0 < R) (hr : R < r) (ht : 0 < t) : Transition Ω (radialTest c r t) := by
  refine ⟨extendEnd_smooth c 0 _ (rise_radial_smooth (hR.trans hr) ht) hout
      (fun _ hz => rise_low ht (hz.trans hr.le)),fun x => ?_,
    fun x hx => radialTest_zero ht (fun he => hx (ho (tail_mono c hr.le he))),?_⟩
  · by_cases hx : x ∈ c.chart.source
    · rw [radialTest,(extendEnd_source _ _ _ hx).eq_of_nhds,comp_apply]
      exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
    rw [radialTest_zero ht fun h' => hx h'.1]
    exact ⟨le_rfl,zero_le_one⟩
  refine ⟨_,h.compact (r+t),fun x hx hn => radialTest_one ht ?_⟩
  exact Classical.byContradiction fun h' => hn ⟨hx,h'⟩
end Diffuse

end JSPPenrose.BrayHalf

