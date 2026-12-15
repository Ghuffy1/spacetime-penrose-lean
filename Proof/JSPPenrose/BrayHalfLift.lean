import JSPPenrose.BrayHalfConfinement

/-! Transport a compactly supported smooth scalar test to the Euclidean chart. -/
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

local instance BrayHalfLiftMeas : MeasurableSpace M := borel M
local instance BrayHalfLiftBorel : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

open Function TopologicalSpace
namespace Diffuse

variable {U V F θ w : M → ℝ}

open FixedProfileJet FixedProfileJet.ExhaustionData FixedProfileJet.Exterior OuterAtlas
variable {c b : SmoothCoordinateChart M} {p : M} {r R q : ℝ}


variable {z : SpatialPoint}

theorem lintegral_support {X : Type*} [MeasurableSpace X] {μ : Measure X} {g : X → ℝ≥0∞}
    {s : Set X} (hs : MeasurableSet s) (hz : ∀ x ∉ s, g x = 0) :
    ∫⁻ x, g x ∂μ = ∫⁻ x in s, g x ∂μ := by
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · exact (indicator_of_mem hx g).symm
  exact (hz x hx).trans (indicator_of_notMem hx g).symm

def chartLift (c : SmoothCoordinateChart M) (w : M → ℝ) : SpatialPoint → ℝ :=
  c.chart.target.indicator (w ∘ c.chart.symm)

omit [T2Space M] in
theorem chartLift_target (w : M → ℝ) (hz : z ∈ c.chart.target) :
    chartLift c w =ᶠ[𝓝 z] w ∘ c.chart.symm := by
  filter_upwards [c.chart.open_target.mem_nhds hz] with y hy
  exact indicator_of_mem hy _

omit [T2Space M] in
theorem chartLift_bound (c : SmoothCoordinateChart M) (hw : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (z : SpatialPoint) : chartLift c w z ∈ Icc (0:ℝ) 1 := by
  by_cases hz : z ∈ c.chart.target
  · rw [(chartLift_target w hz).eq_of_nhds]
    exact hw _
  simp only [chartLift,indicator_of_notMem hz]
  exact ⟨le_rfl,zero_le_one⟩

omit [T2Space M] in
theorem chartLift_support (c : SmoothCoordinateChart M)
    (hk : HasCompactSupport w) (hs : tsupport w ⊆ c.chart.source) :
    IsCompact (c.chart '' tsupport w) ∧ tsupport (chartLift c w) ⊆ c.chart '' tsupport w := by
  have hi : IsCompact (c.chart '' tsupport w) := hk.image_of_continuousOn
    (c.chart.continuousOn.mono hs)
  refine ⟨hi,closure_minimal ?_ hi.isClosed⟩
  intro z hz
  by_cases ht : z ∈ c.chart.target
  · refine ⟨c.chart.symm z,subset_closure ?_,c.chart.right_inv ht⟩
    intro h
    exact hz ((chartLift_target w ht).eq_of_nhds.trans h)
  exact (hz (indicator_of_notMem ht _)).elim

omit [T2Space M] in
theorem chartLift_smooth (c : SmoothCoordinateChart M)
    (hw : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ w) (hk : HasCompactSupport w)
    (hs : tsupport w ⊆ c.chart.source) : ContDiff ℝ ∞ (chartLift c w) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases ht : z ∈ c.chart.target
  · exact (c.scalar_contDiffAt w hw ht).congr_of_eventuallyEq (chartLift_target w ht)
  have hn : z ∉ tsupport (chartLift c w) := by
    intro hz
    obtain ⟨p,hp,rfl⟩ := (chartLift_support c hk hs).2 hz
    exact ht (c.chart.map_source (hs hp))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

omit [T2Space M] in
theorem chartLift_compact (c : SmoothCoordinateChart M)
    (hk : HasCompactSupport w) (hs : tsupport w ⊆ c.chart.source) :
    HasCompactSupport (chartLift c w) := by
  obtain ⟨hi,hsub⟩ := chartLift_support c hk hs
  exact hi.of_isClosed_subset (isClosed_tsupport _) hsub
end Diffuse

end JSPPenrose.BrayHalf

