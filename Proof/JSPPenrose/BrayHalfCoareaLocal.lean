import JSPPenrose.BrayHalfSlice
import JSPPenrose.LocalNormalizedScalarEquation
import JSPPenrose.CompactDefiningGradientBounds

/-! Local coarea as a Fubini identity in an adapted chart. -/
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

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
open scoped Matrix.Norms.Elementwise

namespace Slice

variable {c : SmoothCoordinateChart M} {W : Set M}

theorem volume_chart_lintegral (D : SmoothInitialData M)
    (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hW : MeasurableSet W) (hsub : W ⊆ c.chart.source) {g : M → ℝ≥0∞} (hg : Continuous g) :
    (∫⁻ x in W, g x ∂D.volume) =
      ∫⁻ z in c.chart '' W, ENNReal.ofReal (c.volumeDensity D z) * g (c.chart.symm z) := by
  classical
  let V := c.chart '' W
  have hV := measurable_image hW hsub
  have hs : V ⊆ c.chart.target := image_subset_iff.mpr fun _ hx =>
    c.chart.map_source (hsub hx)
  let v := g ∘ c.chart.symm
  have hv : ContinuousOn v V := hg.comp_continuousOn (c.chart.symm.continuousOn.mono hs)
  have hm : Measurable (V.indicator v) :=
    hv.measurable_piecewise continuousOn_const hV
  have hmap : (∫⁻ z, V.indicator v z ∂c.coordinateVolume D) =
      ∫⁻ x in c.chart.source, V.indicator v (c.chart x) ∂D.volume :=
    lintegral_map' hm.aemeasurable
      (c.chart.continuousOn.aemeasurable c.chart.open_source.measurableSet)
  have heq : (∫⁻ x in W, g x ∂D.volume) =
      ∫⁻ x in c.chart.source, V.indicator v (c.chart x) ∂D.volume := by
    conv_lhs =>
      rw [← Measure.restrict_restrict_of_subset hsub, ← lintegral_indicator hW]
    apply setLIntegral_congr_fun c.chart.open_source.measurableSet
    intro x hx
    dsimp only
    by_cases hw : x ∈ W
    · rw [indicator_of_mem hw,indicator_of_mem (mem_image_of_mem c.chart hw)]
      exact congrArg g (c.chart.left_inv hx).symm
    · have hnot : c.chart x ∉ V := by
        rintro ⟨y,hy,he⟩
        exact hw ((c.chart.injOn (hsub hy) hx he) ▸ hy)
      rw [indicator_of_notMem hw,indicator_of_notMem hnot]
  rw [heq,← hmap,c.coordinateVolume_eq D hi,lintegral_indicator hV,
    Measure.restrict_restrict_of_subset hs,restrict_withDensity hV,
    lintegral_withDensity_eq_lintegral_mul₀
      (((c.volumeDensity_continuousOn D).mono hs).aemeasurable hV).ennreal_ofReal
      (hv.aemeasurable hV)]
  rfl

def rate (D : SmoothInitialData M) (f : M → ℝ) (x : M) : ℝ≥0∞ :=
  ENNReal.ofReal (D.tangentNorm x (D.gradient f x))

theorem chart_rate (D : SmoothInitialData M)
    (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hW : MeasurableSet W) (hsub : W ⊆ c.chart.source)
    (hc : ∀ x ∈ c.chart.source, c.chart x 0 = f x) :
    (∫⁻ x in W, rate D f x ∂D.volume) =
      ∫⁻ z, (c.chart '' W).indicator (density D c) z := by
  rw [lintegral_indicator (measurable_image hW hsub),volume_chart_lintegral (g:=rate D f) D hi hW hsub
    (ENNReal.continuous_ofReal.comp (D.defining_gradient_norm_continuous _ hf))]
  apply setLIntegral_congr_fun (measurable_image hW hsub)
  intro z hz
  have ht : z ∈ c.chart.target := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact c.chart.map_source (hsub hx)
  have he : f =ᶠ[𝓝 (c.chart.symm z)] c.normalCoordinate := by
    filter_upwards [c.chart.open_source.mem_nhds (c.chart.map_target ht)] with x hx
    exact (hc x hx).symm
  dsimp only [rate]
  rw [D.gradient_eq_of_eventuallyEq he,c.normalCoordinate_gradient_norm D ht,
    ← ENNReal.ofReal_mul (c.volumeDensity_nonneg D z)]
  exact congrArg ENNReal.ofReal
    (sqrt_det_mul_sqrt_inverse_normal _ (c.metricInCoordinates_posDef D ht))

theorem coarea_local (D : SmoothInitialData M)
    (hi : ∀ x ∈ c.chart.source, (𝓡∂ 3).IsInteriorPoint x)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hW : MeasurableSet W) (hsub : W ⊆ c.chart.source)
    (hc : ∀ x ∈ c.chart.source, c.chart x 0 = f x) :
    Measurable (fun t => D.surfaceAreaMeasure (W ∩ {x | f x = t})) ∧
    (∫⁻ t, D.surfaceAreaMeasure (W ∩ {x | f x = t})) =
      ∫⁻ x in W, rate D f x ∂D.volume := by
  simp_rw [on_level D hW hsub hc]
  rw [chart_rate D hi hf hW hsub hc]
  exact fubini (measurable_density D (measurable_image hW hsub)
    (image_subset_iff.mpr fun _ hx => c.chart.map_source (hsub hx)))

end Slice

end JSPPenrose.BrayHalf

