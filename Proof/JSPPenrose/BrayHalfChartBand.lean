import JSPPenrose.BrayHalfShellPair
import JSPPenrose.BrayHalfShellChop
import JSPPenrose.BrayHalfExteriorPair
import JSPPenrose.BrayHalfCompare
import JSPPenrose.BrayHalfRadial
import JSPPenrose.LocalCoordinateScalarCurvature
import JSPPenrose.LocalCoordinateIntegral

/-! Annular integrals in an end chart. -/
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfChartBandMeas : MeasurableSpace M := borel M
local instance BrayHalfChartBandBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

open JSPPenrose.BrayHalf.Shell
variable {F G : SpatialPoint → ℝ} {m C ε t ρ E q u l : ℝ} {D : SmoothInitialData M}


theorem mem_chart_band (hp : p ∈ c.chart.source) :
    p ∈ annulus c a b ↔ c.chart p ∈ band a b := by
  refine ⟨annulus_norm,fun h => ⟨⟨hp,h.1⟩,?_⟩⟩
  exact fun hx => (not_lt.mpr h.2) hx.2

theorem Tail.target_band (h : Tail U c a) : band a b ⊆ c.chart.target :=
  fun _ hx => h.target _ hx.1

theorem Tail.band_mono (h : Tail U c r) (ha : r ≤ a) : band a b ⊆ c.chart.target :=
  (h.mono ha).target_band

theorem annulus_mono (ha : a ≤ r) (hb : R ≤ b) : annulus c r R ⊆ annulus c a b :=
  sdiff_subset_sdiff (tail_mono c ha) (tail_mono c hb)

variable [T2Space M]

theorem integral_band (hi : ∀ p : M, (I₃).IsInteriorPoint p)
    (D : SmoothInitialData M) (he : Tail U c a) (b : ℝ) (hf : Continuous f) :
    (∫ p in annulus c a b, f p ∂D.volume) =
      ∫ x in band a b, c.volumeDensity D x * f (c.chart.symm x) := by
  let F : SpatialPoint → ℝ := f ∘ c.chart.symm
  have hc : ContinuousOn F c.chart.target := hf.comp_continuousOn c.chart.continuousOn_symm
  have hm := (c.aestronglyMeasurable_coordinateVolume_of_continuousOn D (fun p _ => hi p)
    hc).indicator (band_meas a b)
  have ha := c.integral_volumeDensity D (fun p _ => hi p) _ hm
  have hs : annulus c a b ⊆ c.chart.source := fun _ h => h.1.1
  calc
    _ = ∫ p in c.chart.source, (annulus c a b).indicator f p ∂D.volume := by
      rw [setIntegral_indicator (measurable_annulus _ _ _),inter_eq_right.mpr hs]
    _ = ∫ p in c.chart.source, (band a b).indicator F (c.chart p) ∂D.volume := by
      apply setIntegral_congr_fun c.chart.open_source.measurableSet
      intro p hp
      dsimp only
      by_cases h : p ∈ annulus c a b
      · rw [indicator_of_mem h,indicator_of_mem ((mem_chart_band hp).mp h)]
        simp only [F,Function.comp_apply,c.chart.left_inv hp]
      rw [indicator_of_notMem h,indicator_of_notMem (mt (mem_chart_band hp).mpr h)]
    _ = _ := by
      rw [ha]
      have hfun : (fun x => c.volumeDensity D x * (band a b).indicator F x) =
          (band a b).indicator (fun x => c.volumeDensity D x * f (c.chart.symm x)) := by
        ext x
        by_cases hx : x ∈ band a b <;> simp [F,hx]
      rw [hfun,setIntegral_indicator (band_meas _ _),inter_eq_right.mpr he.target_band]

theorem integrable_annulus (D : SmoothInitialData M) (he : Tail U c a) (b : ℝ)
    (hf : Continuous f) : IntegrableOn f (annulus c a b) D.volume :=
  (D.continuous_integrableOn_compact hf (he.compact b)).mono_set
    fun _ hx => ⟨subset_closure (he.inside hx.1), hx.2⟩

theorem integrable_core (D : SmoothInitialData M) (he : Tail U c a) (b : ℝ)
    (hf : Continuous f) : IntegrableOn f (U \ chartOuterTail c b) D.volume :=
  (D.continuous_integrableOn_compact hf (he.compact b)).mono_set
    fun _ hx => ⟨subset_closure hx.1, hx.2⟩

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
