import JSPPenrose.BrayHalfSlice
import JSPPenrose.LocalCoordinateIntegral

/-! Change variables on a measurable subset of a chart and compare three densities there. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace AMOuter

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {D D₁ D₂ : SmoothInitialData M} {c : SmoothCoordinateChart M} {f g h : M → ℝ}
  {K W A T : Set M}

open scoped Matrix.Norms.Elementwise RealInnerProductSpace
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

open JSPPenrose.BrayHalf.Slice

def patchIntegrand (c : SmoothCoordinateChart M) (D : SmoothInitialData M) (f : M → ℝ)
    (x : SpatialPoint) := c.volumeDensity D x * f (c.chart.symm x)

theorem patch_integral (c : SmoothCoordinateChart M) (D : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hf : Continuous f)
    (hW : MeasurableSet W) (hs : W ⊆ c.chart.source) :
    (∫ p in W, f p ∂D.volume) = ∫ x in c.chart '' W, patchIntegrand c D f x := by
  let F := f ∘ c.chart.symm
  let U := c.chart '' W
  have hu : MeasurableSet U := measurable_image hW hs
  have ht : U ⊆ c.chart.target := image_subset_iff.mpr fun _ h => c.chart.map_source (hs h)
  have hc : ContinuousOn F c.chart.target := hf.comp_continuousOn c.chart.continuousOn_symm
  have hm := (c.aestronglyMeasurable_coordinateVolume_of_continuousOn D (fun p _ => hi p) hc).indicator hu
  have ha := c.integral_volumeDensity D (fun p _ => hi p) _ hm
  calc
    _ = ∫ p in c.chart.source, W.indicator f p ∂D.volume := by
      rw [setIntegral_indicator hW,inter_eq_right.mpr hs]
    _ = ∫ p in c.chart.source, U.indicator F (c.chart p) ∂D.volume := by
      apply setIntegral_congr_fun c.chart.open_source.measurableSet
      intro p hp
      dsimp only
      by_cases h : p ∈ W
      · rw [indicator_of_mem h,indicator_of_mem (mem_image_of_mem c.chart h)]
        simp only [F,Function.comp_apply,c.chart.left_inv hp]
      have hn : c.chart p ∉ U := by
        rintro ⟨y,hy,he⟩
        exact h ((c.chart.injOn (hs hy) hp he) ▸ hy)
      rw [indicator_of_notMem h,indicator_of_notMem hn]
    _ = _ := by
      rw [ha]
      have he : (fun x => c.volumeDensity D x * U.indicator F x) =
          U.indicator (patchIntegrand c D f) := by
        ext x
        by_cases hx : x ∈ U <;> simp [F,hx,patchIntegrand]
      rw [he,setIntegral_indicator hu,inter_eq_right.mpr ht]

theorem patch_integrable (c : SmoothCoordinateChart M) (D : SmoothInitialData M)
    (hf : Continuous f) (hK : IsCompact K) (hs : K ⊆ c.chart.source) (hw : W ⊆ K) :
    IntegrableOn (patchIntegrand c D f) (c.chart '' W) := by
  have ht : c.chart '' K ⊆ c.chart.target :=
    image_subset_iff.mpr fun _ h => c.chart.map_source (hs h)
  have hc : ContinuousOn (patchIntegrand c D f) c.chart.target :=
    (c.volumeDensity_continuousOn D).mul (hf.comp_continuousOn c.chart.continuousOn_symm)
  exact ((hc.mono ht).integrableOn_compact
    (hK.image_of_continuousOn (c.chart.continuousOn.mono hs))).mono_set (image_mono hw)

theorem patch_compare (D D₁ D₂ : SmoothInitialData M)
    (hi : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p)
    (hK : IsCompact K) (hk : K ⊆ c.chart.source) (hW : MeasurableSet W) (hs : W ⊆ K)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hl : ∀ p ∈ W, c.volumeDensity D (c.chart p)*f p ≤
      c.volumeDensity D₁ (c.chart p)*g p + c.volumeDensity D₂ (c.chart p)*h p) :
    (∫ p in W, f p ∂D.volume) ≤ (∫ p in W, g p ∂D₁.volume) + ∫ p in W, h p ∂D₂.volume := by
  have hf' := patch_integrable c D hf hK hk hs
  have hg' := patch_integrable c D₁ hg hK hk hs
  have hh' := patch_integrable c D₂ hh hK hk hs
  rw [patch_integral c D hi hf hW (hs.trans hk),patch_integral c D₁ hi hg hW (hs.trans hk),
    patch_integral c D₂ hi hh hW (hs.trans hk),← integral_add hg' hh']
  apply setIntegral_mono_on hf' (hg'.add hh') (measurable_image hW (hs.trans hk))
  rintro _ ⟨p,hp,rfl⟩
  simp only [patchIntegrand,Pi.add_apply,c.chart.left_inv (hk (hs hp))]
  exact hl p hp

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
