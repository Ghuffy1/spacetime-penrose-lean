import JSPPenrose.WindowOutermost

/-! Testing an arbitrary smooth expansion bound in one coordinate chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


/-- To prove a pointwise expansion bound it suffices to test exterior
supports in any single smooth chart through the point. -/
theorem boundAt_of_chart (hy : y ∈ c.chart.target)
    (hb : ∀ φ : SpatialPoint → ℝ, ContDiffAt ℝ 2 φ y → grad φ y ≠ 0 → φ y = 0 →
      (∀ᶠ z in 𝓝 y, c.chart.symm z ∈ E → φ z ≤ 0) → chartExpansion data c s φ y ≤ k) :
    BoundAt data s k E (c.chart.symm y) := by
  intro e w hw he φ hφ hv hz hs
  let f := φ ∘ e.chart
  obtain ⟨hf,hv',ht⟩ := intrinsic_chart_leaf data s hw hφ hv
  change ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) 2 f (e.chart.symm w) at hf
  change mvfderiv (I:=𝓡∂ 3) f (e.chart.symm w) ≠ 0 at hv'
  change data.levelMeanCurvature f (e.chart.symm w) +
    s * data.levelTensorTrace f (e.chart.symm w) = _ at ht
  rw [he] at hf hv' ht
  rw [← ht,← chartExpansion_intrinsic data s hy hf]
  have hv'' := level_covector hy (hf.mdifferentiableAt (by norm_num)) hv'
  have heq : e.chart (c.chart.symm y) = w := by rw [← he,e.chart.right_inv hw]
  refine hb _ (c.scalar_contDiffAt_of_contMDiffAt_two f hy hf) hv''
    (show φ (e.chart (c.chart.symm y)) = 0 by rwa [heq]) ?_
  have hm : c.chart.symm y ∈ e.chart.source := he ▸ e.chart.map_target hw
  have hh : Tendsto (e.chart ∘ c.chart.symm) (𝓝 y) (𝓝 w) := by
    simpa only [heq] using (e.chart.continuousAt hm).tendsto.comp (c.chart.continuousAt_symm hy).tendsto
  filter_upwards [hh.eventually hs,(c.chart.continuousAt_symm hy).preimage_mem_nhds
    (e.chart.open_source.mem_nhds hm)] with z hz' hq hE
  apply hz'
  rw [Function.comp_apply,e.chart.left_inv hq]
  exact hE

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
