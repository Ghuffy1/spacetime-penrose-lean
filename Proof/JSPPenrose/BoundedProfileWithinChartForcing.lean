module

public import JSPPenrose.IntrinsicProfileFiniteSource
public import JSPPenrose.BoundedL2Multiplier

/-! The completed sourceWithin gives bounded forcing in a smooth boundary chart. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped ContDiff Manifold Topology ENNReal
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance boundedWithinChartForcingMeasurableSpace : MeasurableSpace M := borel M
local instance boundedWithinChartForcingBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_bounded_profileWithin_chart_forcing
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (prescribedRegion : Set M) (hprescribedRegion : UniqueMDiffOn (𝓡∂ 3) prescribedRegion)
    (hdomain : closure domain ⊆ prescribedRegion)
    (region : Set SpatialPoint) (hregion : MeasurableSet region)
    (parametrization : SpatialPoint → M) (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : EqOn inverse parametrization region)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse (volume.restrict region) ≤ measureBound • data.volume)
    (density : SpatialPoint → ℝ) (hdensity : Continuous density)
    (densityUpper : ℝ) (hdensityUpper : 0 ≤ densityUpper)
    (hdensityBound : ∀ point, |density point| ≤ densityUpper)
    (localGraph : IntrinsicH1 data domain hcompact →L[ℝ] H1amb region)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : M → ℝ)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed prescribedRegion)
    (capillarity heightBound : ℝ) (hheightBound : 0 ≤ heightBound) :
    ∃ sourceBound ≥ (0 : ℝ), ∀ function : IntrinsicH1 data domain hcompact,
      (∀ᵐ point ∂volume.restrict region, |localGraph function 0 point| ≤ heightBound) →
      ∃ forcing : L2D region,
        (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
          (fun point => density point *
            (profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function
              (parametrization point) - capillarity * localGraph function 0 point)) ∧
        ∀ᵐ point ∂volume.restrict region,
          |forcing point| ≤ densityUpper * (sourceBound + |capillarity| * heightBound) := by
  obtain ⟨sourceBound, hsourceBound, hsource⟩ :=
    exists_profileSourceWithin_ae_bound data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed
  refine ⟨sourceBound, hsourceBound, ?_⟩
  intro function hheight
  let source := profileSourceWithin data hcompact prescribedRegion hprescribedRegion hdomain scale hscale prescribed hprescribed function
  let pulled := ChartLpTransfer.pullback inverse hinverse measureBound hmeasureBound hdomination source
  let forcing := BoundedL2Multiplier.scalar density hdensity.aestronglyMeasurable densityUpper
    (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hdensityBound point)
    (pulled - capillarity • localGraph function 0)
  have hpulled := ChartLpTransfer.pullback_ae_eq inverse hinverse measureBound hmeasureBound hdomination source
  have hquasi : QuasiMeasurePreserving inverse (volume.restrict region) data.volume :=
    ⟨hinverse.aemeasurable, Measure.absolutelyContinuous_of_le_smul hdomination⟩
  have hforcing : (forcing : SpatialPoint → ℝ) =ᵐ[volume.restrict region]
      (fun point => density point * (source (parametrization point) - capillarity * localGraph function 0 point)) := by
    filter_upwards [BoundedL2Multiplier.scalar_ae density hdensity.aestronglyMeasurable densityUpper
        (Eventually.of_forall fun point => by simpa only [Real.norm_eq_abs] using hdensityBound point)
        (pulled - capillarity • localGraph function 0),
      Lp.coeFn_sub pulled (capillarity • localGraph function 0),
      Lp.coeFn_smul capillarity (localGraph function 0), hpulled, ae_restrict_mem hregion]
      with point hproduct hsub hsmul hpull hpoint
    change forcing point = _
    rw [hproduct, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hpull, hinverseEq hpoint]
  refine ⟨forcing, hforcing, ?_⟩
  filter_upwards [hforcing, hquasi.ae (hsource function), hheight, ae_restrict_mem hregion]
    with point hvalue hsourceAt hheightAt hpoint
  rw [hvalue, abs_mul]
  have hsourceAt' : |source (parametrization point)| ≤ sourceBound := by
    change |source (inverse point)| ≤ sourceBound at hsourceAt
    rwa [hinverseEq hpoint] at hsourceAt
  apply mul_le_mul (hdensityBound point) _ (abs_nonneg _) hdensityUpper
  exact (abs_sub _ _).trans (add_le_add hsourceAt'
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hheightAt (abs_nonneg capillarity)))

end

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
