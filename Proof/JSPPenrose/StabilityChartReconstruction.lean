import JSPPenrose.SurfaceScalarIntegration
import JSPPenrose.ChartLpTransfer
import EllipticPdes.Analysis.LpExtendByZero

/-!
An actual compact surface chart gives a bounded reconstruction from
Euclidean L2 classes to the induced surface L2 space.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Classical ContDiff ENNReal Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

local instance stabilityChartReconstructionInstance0 : MeasurableSpace M := borel M
local instance stabilityChartReconstructionInstance1 : BorelSpace M := ⟨rfl⟩
local instance stabilityChartReconstructionInstance2 : MeasurableSpace S := borel S
local instance stabilityChartReconstructionInstance3 : BorelSpace S := ⟨rfl⟩

def surfaceCoordinateMap (center : S) : S → SurfacePoint :=
  (extChartAt (𝓡 2) center).source.piecewise (extChartAt (𝓡 2) center) (fun _ => 0)

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
theorem surfaceCoordinateMap_measurable (center : S) :
    Measurable (surfaceCoordinateMap center) :=
  (continuousOn_extChartAt center).measurable_piecewise continuousOn_const
    (isOpen_extChartAt_source center).measurableSet

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
theorem surfaceCoordinateMap_of_mem_source (center : S) {point : S}
    (hpoint : point ∈ (extChartAt (𝓡 2) center).source) :
    surfaceCoordinateMap center point = (extChartAt (𝓡 2) center) point :=
  piecewise_eq_of_mem _ _ _ hpoint

theorem exists_surfaceCoordinateMap_domination (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) {compact : Set S}
    (hcompact : IsCompact compact) (hsource : compact ⊆ (extChartAt (𝓡 2) center).source) :
    ∃ bound : ℝ≥0∞, bound ≠ ⊤ ∧
      Measure.map (surfaceCoordinateMap center) ((surface.inducedAreaMeasure data).restrict compact) ≤
        bound • (volume : Measure SurfacePoint) := by
  classical
  let chart := extChartAt (𝓡 2) center
  let image := chart '' compact
  have himageCompact : IsCompact image :=
    hcompact.image_of_continuousOn ((continuousOn_extChartAt center).mono hsource)
  have himageTarget : image ⊆ chart.target := by
    rintro _ ⟨point, hpoint, rfl⟩
    exact chart.map_source (hsource hpoint)
  have hdensity : ContinuousOn (surface.chartAreaDensity data center) image := by
    intro point hpoint
    exact (surface.chartAreaDensity_contDiffAt data center
      (himageTarget hpoint)).continuousAt.continuousWithinAt
  obtain ⟨realBound, hrealBound⟩ := himageCompact.exists_bound_of_continuousOn hdensity
  let bound : ℝ≥0∞ := ENNReal.ofReal (max realBound 1)
  refine ⟨bound, ENNReal.ofReal_ne_top, ?_⟩
  apply Measure.le_iff.mpr
  intro region hregion
  have hselected :
      (surfaceCoordinateMap center) ⁻¹' region ∩ compact = chart.symm '' (region ∩ image) := by
    ext point
    constructor
    · rintro ⟨hpoint, hcompactPoint⟩
      refine ⟨chart point, ⟨?_, point, hcompactPoint, rfl⟩, chart.left_inv (hsource hcompactPoint)⟩
      change surfaceCoordinateMap center point ∈ region at hpoint
      rwa [surfaceCoordinateMap_of_mem_source center (hsource hcompactPoint)] at hpoint
    · rintro ⟨coordinate, ⟨hcoordinate, himage⟩, rfl⟩
      rcases himage with ⟨point, hcompactPoint, rfl⟩
      rw [chart.left_inv (hsource hcompactPoint)]
      refine ⟨?_, hcompactPoint⟩
      change surfaceCoordinateMap center point ∈ region
      rwa [surfaceCoordinateMap_of_mem_source center (hsource hcompactPoint)]
  rw [Measure.map_apply (surfaceCoordinateMap_measurable center) hregion,
    Measure.restrict_apply ((surfaceCoordinateMap_measurable center) hregion), hselected,
    surface.inducedAreaMeasure_chart_image data center
      (hregion.inter himageCompact.isClosed.measurableSet)
      (inter_subset_right.trans himageTarget), smul_apply, smul_eq_mul]
  calc
    (∫⁻ point in region ∩ image, ENNReal.ofReal (surface.chartAreaDensity data center point)) ≤
        ∫⁻ _ in region ∩ image, bound := by
      apply setLIntegral_mono' (hregion.inter himageCompact.isClosed.measurableSet)
      intro point hpoint
      apply ENNReal.ofReal_le_ofReal
      have hboundPoint : |surface.chartAreaDensity data center point| ≤ realBound := by
        simpa only [Real.norm_eq_abs] using hrealBound point hpoint.2
      exact (le_abs_self _).trans
        (hboundPoint.trans (le_max_left realBound 1))
    _ = bound * (volume : Measure SurfacePoint) (region ∩ image) := setLIntegral_const _ _
    _ ≤ bound * (volume : Measure SurfacePoint) region :=
      mul_le_mul_right (measure_mono inter_subset_left) bound

def chartValueReconstruction (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (compact : Set S) (hcompact : MeasurableSet compact)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) ≤ bound • (volume : Measure SurfacePoint)) :
    Lp ℝ 2 (volume : Measure SurfacePoint) →L[ℝ] Lp ℝ 2 (surface.inducedAreaMeasure data) :=
  (lpExtendByZero (surface.inducedAreaMeasure data) 2 compact hcompact).toContinuousLinearMap.comp
    (ChartLpTransfer.pullback (surfaceCoordinateMap center) (surfaceCoordinateMap_measurable center)
      bound hbound hdomination)

omit [T2Space M] in
theorem chartValueReconstruction_norm_apply_le (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set S) (hcompact : MeasurableSet compact)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) ≤ bound • (volume : Measure SurfacePoint))
    (value : Lp ℝ 2 (volume : Measure SurfacePoint)) :
    ‖surface.chartValueReconstruction data center compact hcompact bound hbound hdomination value‖ ≤
      bound.toReal ^ (1 / (2 : ℝ)) * ‖value‖ := by
  change ‖lpExtendByZero (surface.inducedAreaMeasure data) 2 compact hcompact
    (ChartLpTransfer.pullback (surfaceCoordinateMap center) (surfaceCoordinateMap_measurable center)
      bound hbound hdomination value)‖ ≤ _
  rw [(lpExtendByZero (surface.inducedAreaMeasure data) 2 compact hcompact).norm_map]
  exact ((ChartLpTransfer.pullback (surfaceCoordinateMap center) (surfaceCoordinateMap_measurable center)
    bound hbound hdomination).le_opNorm value).trans
      (mul_le_mul_of_nonneg_right (ChartLpTransfer.pullback_norm_le (surfaceCoordinateMap center)
        (surfaceCoordinateMap_measurable center) bound hbound hdomination) (norm_nonneg value))

omit [T2Space M] in
theorem chartValueReconstruction_norm_le (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set S) (hcompact : MeasurableSet compact)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) ≤ bound • (volume : Measure SurfacePoint)) :
    ‖surface.chartValueReconstruction data center compact hcompact bound hbound hdomination‖ ≤
      bound.toReal ^ (1 / (2 : ℝ)) :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
    (surface.chartValueReconstruction_norm_apply_le data center compact hcompact bound hbound hdomination)

omit [T2Space M] in
theorem chartValueReconstruction_ae_eq (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set S) (hcompact : MeasurableSet compact)
    (hsource : compact ⊆ (extChartAt (𝓡 2) center).source)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) ≤ bound • (volume : Measure SurfacePoint))
    (value : Lp ℝ 2 (volume : Measure SurfacePoint)) :
    (surface.chartValueReconstruction data center compact hcompact bound hbound hdomination value : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data]
        compact.indicator (fun point => value ((extChartAt (𝓡 2) center) point)) := by
  have hpullback := ChartLpTransfer.pullback_ae_eq (surfaceCoordinateMap center)
    (surfaceCoordinateMap_measurable center) bound hbound hdomination value
  have hpullbackOn := (ae_restrict_iff' hcompact).mp hpullback
  have hextension := coeFn_lpExtendByZero hcompact
    (ChartLpTransfer.pullback (surfaceCoordinateMap center) (surfaceCoordinateMap_measurable center)
      bound hbound hdomination value)
  filter_upwards [hextension, hpullbackOn] with point hextensionPoint hpullbackPoint
  change lpExtendByZero (surface.inducedAreaMeasure data) 2 compact hcompact
    (ChartLpTransfer.pullback (surfaceCoordinateMap center) (surfaceCoordinateMap_measurable center)
      bound hbound hdomination value) point = _
  rw [hextensionPoint]
  by_cases hpoint : point ∈ compact
  · rw [indicator_of_mem hpoint, indicator_of_mem hpoint, hpullbackPoint hpoint,
      surfaceCoordinateMap_of_mem_source center (hsource hpoint)]
  · rw [indicator_of_notMem hpoint, indicator_of_notMem hpoint]

omit [T2Space M] in
theorem chartValueReconstruction_ae_eq_of_representative (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set S) (hcompact : MeasurableSet compact)
    (hsource : compact ⊆ (extChartAt (𝓡 2) center).source)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) ≤ bound • (volume : Measure SurfacePoint))
    (value : Lp ℝ 2 (volume : Measure SurfacePoint)) (representative : SurfacePoint → ℝ)
    (hrepresentative : (value : SurfacePoint → ℝ) =ᵐ[volume] representative) :
    (surface.chartValueReconstruction data center compact hcompact bound hbound hdomination value : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data]
        compact.indicator (representative ∘ (extChartAt (𝓡 2) center)) := by
  have hquasi : QuasiMeasurePreserving (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) volume :=
    ⟨(surfaceCoordinateMap_measurable center).aemeasurable,
      Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hpullback := hquasi.ae_eq_comp hrepresentative
  have hpullbackOn := (ae_restrict_iff' hcompact).mp hpullback
  filter_upwards [surface.chartValueReconstruction_ae_eq data center compact hcompact hsource
    bound hbound hdomination value, hpullbackOn] with point hvalue hpoint
  rw [hvalue]
  by_cases hmem : point ∈ compact
  · simp only [indicator_of_mem hmem, Function.comp_apply]
    have hequal := hpoint hmem
    change (value : SurfacePoint → ℝ) (surfaceCoordinateMap center point) =
      representative (surfaceCoordinateMap center point) at hequal
    rwa [surfaceCoordinateMap_of_mem_source center (hsource hmem)] at hequal
  · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]

omit [T2Space M] in
theorem chartValueReconstruction_actual_scalar (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (compact : Set S) (hcompact : MeasurableSet compact)
    (hsource : compact ⊆ (extChartAt (𝓡 2) center).source)
    (bound : ℝ≥0∞) (hbound : bound ≠ ⊤)
    (hdomination : Measure.map (surfaceCoordinateMap center)
      ((surface.inducedAreaMeasure data).restrict compact) ≤ bound • (volume : Measure SurfacePoint))
    (value : Lp ℝ 2 (volume : Measure SurfacePoint)) (representative : SurfacePoint → ℝ)
    (hrepresentative : (value : SurfacePoint → ℝ) =ᵐ[volume] representative)
    (scalar : S → ℝ)
    (hequal : ∀ point ∈ compact, representative ((extChartAt (𝓡 2) center) point) = scalar point)
    (hzero : ∀ point, point ∉ compact → scalar point = 0) :
    (surface.chartValueReconstruction data center compact hcompact bound hbound hdomination value : S → ℝ)
      =ᵐ[surface.inducedAreaMeasure data] scalar := by
  apply (surface.chartValueReconstruction_ae_eq_of_representative data center compact hcompact
    hsource bound hbound hdomination value representative hrepresentative).trans
  exact Eventually.of_forall fun point => by
    by_cases hpoint : point ∈ compact
    · rw [indicator_of_mem hpoint]
      exact hequal point hpoint
    · rw [indicator_of_notMem hpoint, hzero point hpoint]

end

end JSPPenrose.EmbeddedSurface
