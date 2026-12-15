module

public import JSPPenrose.CofinalScalarC1Limit
public import JSPPenrose.RegionalC1WeakModels

/-!
The C1 limit of cofinal classical scalar solutions satisfies the actual
density-weighted equation on an interior ball about every interior point.
The local equations use the same subsequence and scalar limit as the
global extraction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem interior_localWeakSol_of_regional_C1_limit
    {I : Type*} (data : SmoothInitialData M) (centers : I → M)
    (regions : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (regions patch))
    (htarget : ∀ patch, regions patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      regions patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (sequence : ℕ → M → ℝ) (limit coefficient regularizer forcing : M → ℝ)
    (hcoefficient : Continuous coefficient) (hregularizer : Continuous regularizer)
    (hforcing : Continuous forcing)
    (hregular : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) point)
    (hequation : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (sequence index) point =
          data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hvalues : ∀ patch, TendstoUniformlyOn
      (fun index => sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (regions patch))
    (hderivatives : ∀ patch, TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
        (regions patch))
      (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (regions patch))
      atTop (regions patch)) :
    ∀ point, (𝓡∂ 3).IsInteriorPoint point →
      ∃ chart : SmoothCoordinateChart M, point ∈ chart.chart.source ∧
        ∃ radius > (0 : ℝ), closedBall (chart.chart point) radius ⊆ chart.chart.target ∧
          LocalWeakSol (ball (chart.chart point) radius)
            (weightedInverseMetric (chart.metricInCoordinates data)) (fun _ _ => 0) (fun _ => 0)
            (fun coordinate => Real.sqrt (chart.metricInCoordinates data coordinate).det *
              data.regularizedLaplacianSource limit coefficient regularizer forcing (chart.chart.symm coordinate))
            (limit ∘ chart.chart.symm) (fun direction => partialD direction (limit ∘ chart.chart.symm)) := by
  intro point hinterior
  obtain ⟨cover, hpointSource, hregion⟩ := hcover point
  obtain ⟨patch, hpatchCenter⟩ := InteriorScalarPatch.exists_centered point hinterior
  have hpatchSource : patch.coordinates.center ∈ (extChartAt (𝓡∂ 3) (centers cover)).source := by
    simpa only [InteriorScalarPatch.coordinates, hpatchCenter] using hpointSource
  have hpatchRegion : regions cover ∈ 𝓝[range (𝓡∂ 3)]
      (extChartAt (𝓡∂ 3) (centers cover) patch.coordinates.center) := by
    simpa only [InteriorScalarPatch.coordinates, hpatchCenter] using hregion
  obtain ⟨outerRadius, houterRadius, hinnerTarget, hparametrization, hreverseMaps, hreverse⟩ :=
    patch.coordinates.exists_inner_target_in_extChart_region (centers cover) hpatchSource hpatchRegion
  let compact := closedBall patch.base outerRadius
  let region := ball patch.base (outerRadius / 2)
  have hcompactSet : IsCompact compact := isCompact_closedBall _ _
  have hcompactUnique : UniqueDiffOn ℝ compact := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    exact ⟨patch.base, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ houterRadius)⟩
  have hcompactTarget : compact ⊆ patch.coordinates.target := by
    simpa only [compact, InteriorScalarPatch.coordinates, InteriorScalarPatch.base, inter_univ] using hinnerTarget
  have hparametrization' : MapsTo patch.coordinates.parametrization compact
      (extChartAt (𝓡∂ 3) (centers cover)).source := by
    simpa only [compact, InteriorScalarPatch.coordinates, InteriorScalarPatch.base, inter_univ] using hparametrization
  have hreverseMaps' : MapsTo (patch.coordinates.reverseTransition (centers cover)) compact (regions cover) := by
    simpa only [compact, InteriorScalarPatch.coordinates, InteriorScalarPatch.base, inter_univ] using hreverseMaps
  have hreverse' : ContDiffOn ℝ 1 (patch.coordinates.reverseTransition (centers cover)) compact := by
    have h := hreverse.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
    simpa only [compact, InteriorScalarPatch.coordinates, InteriorScalarPatch.base, inter_univ] using h
  have hconvergence := patch.coordinates.C1_convergence_from_extChart_region (centers cover)
    compact (regions cover) hcompactSet hcompactUnique hcompactTarget (hcompact cover) (htarget cover)
    hparametrization' hreverseMaps' hreverse' sequence limit hregular hlimit (hvalues cover) (hderivatives cover)
  let chart := interiorSmoothCoordinateChart patch.center
  have hchartTarget : compact ⊆ chart.chart.target := by
    intro coordinate hcoordinate
    exact patch.closedBall_subset_target
      (closedBall_subset_closedBall patch.radius_le_outerRadius (hcompactTarget hcoordinate))
  have hsubset : region ⊆ compact :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hmanifoldCompact : IsCompact (chart.chart.symm '' compact) :=
    hcompactSet.image_of_continuousOn (chart.chart.continuousOn_symm.mono hchartTarget)
  have hsequenceIntrinsic : ∀ᶠ index in atTop, ∀ coordinate ∈ compact,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (chart.chart.symm coordinate) := by
    filter_upwards [hregular _ hmanifoldCompact] with index hindex
    intro coordinate hcoordinate
    exact hindex _ ⟨coordinate, hcoordinate, rfl⟩
  have hsequenceCoordinate : ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index ∘ chart.chart.symm) region := by
    filter_upwards [hconvergence.1] with index hindex
    exact hindex.mono hsubset
  have hweakSequence : ∀ᶠ index in atTop,
      LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
        (fun _ _ => 0) (fun _ => 0)
        (chart.scaledCoordinateSource data (sequence index) coefficient regularizer forcing 1)
        (sequence index ∘ chart.chart.symm)
        (fun direction => partialD direction (sequence index ∘ chart.chart.symm)) := by
    filter_upwards [hsequenceIntrinsic, hequation _ hmanifoldCompact] with index hindex hequationIndex
    apply chart.normalized_scalar_localWeakSol_on_compact_chart data compact region hcompactSet
      ⟨patch.base, mem_closedBall_self houterRadius.le⟩ isOpen_ball hsubset hchartTarget
      (sequence index) coefficient regularizer forcing 1 hcoefficient hregularizer hforcing
      (fun coordinate hcoordinate => hindex coordinate (hsubset hcoordinate))
    intro coordinate hcoordinate
    have hcoordinateTarget := hcompactTarget (hsubset hcoordinate)
    have hinteriorCoordinate := patch.parametrization_isInterior hcoordinateTarget
    simpa only [one_mul] using hequationIndex _ ⟨coordinate, hsubset hcoordinate, rfl⟩ hinteriorCoordinate
  have hlimitWeak := chart.regularized_localWeakSol_of_C1_limit data region compact isOpen_ball hcompactSet
    hsubset hchartTarget sequence limit coefficient regularizer forcing hcoefficient hregularizer hforcing
    (fun _ => 1) 1 tendsto_const_nhds hsequenceCoordinate hsequenceIntrinsic hlimit hconvergence.2.2
    (fun coordinate hcoordinate => closedBall_mem_nhds_of_mem
      (ball_subset_ball (by linarith : outerRadius / 2 ≤ outerRadius) hcoordinate)) hweakSequence
  refine ⟨chart, ?_, outerRadius / 2, by positivity, ?_, ?_⟩
  · have h := mem_interiorSmoothCoordinateChart_source patch.isInterior
    simpa only [chart, hpatchCenter] using h
  · have hsmall : closedBall patch.base (outerRadius / 2) ⊆ chart.chart.target :=
      (closedBall_subset_closedBall (by linarith)).trans hchartTarget
    simpa only [chart, InteriorScalarPatch.base, hpatchCenter] using hsmall
  · have hsource : chart.scaledCoordinateSource data limit coefficient regularizer forcing 1 =
        fun coordinate => Real.sqrt (chart.metricInCoordinates data coordinate).det *
          data.regularizedLaplacianSource limit coefficient regularizer forcing (chart.chart.symm coordinate) := by
      funext coordinate
      simp only [SmoothCoordinateChart.scaledCoordinateSource, one_mul]
    rw [hsource] at hlimitWeak
    simpa only [region, chart, InteriorScalarPatch.base, hpatchCenter] using hlimitWeak

theorem exists_C1_limit_with_interior_weak_equations_of_cofinal_scalar_solutions
    (endChart : AsymptoticEnd M) (data : SmoothInitialData M)
    (coefficient regularizer forcing lift : M → ℝ)
    (hcoefficient : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ coefficient)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerPositive : ∀ point, 0 < regularizer point)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (domain : ℕ → Set M) (sequence : ℕ → M → ℝ)
    (hcofinal : ∀ compact : Set M, IsCompact compact →
      ∀ᶠ index in atTop, compact ⊆ interior (domain index))
    (hregular : ∀ index, ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (domain index))
    (hequation : ∀ index point, point ∈ interior (domain index) →
      (𝓡∂ 3).IsInteriorPoint point →
      -data.laplacian (sequence index) point =
        data.regularizedLaplacianSource (sequence index) coefficient regularizer forcing point)
    (hneumann : ∀ index (point : BoundaryPoint M), point.val ∈ interior (domain index) →
      mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = -1)
    (tailBound : M → ℝ) (htailContinuous : Continuous tailBound)
    (htail : ∀ index point, point ∈ domain index → |sequence index point| ≤ tailBound point)
    (htailDecay : Tendsto tailBound (cocompact M) (𝓝 0)) :
    ∃ centers : Set M, centers.Countable ∧ ∃ region : centers → Set SpatialPoint,
      (∀ patch, IsCompact (region patch)) ∧
      (∀ patch, Convex ℝ (region patch)) ∧
      (∀ patch, UniqueDiffOn ℝ (region patch)) ∧
      (∀ patch, region patch ⊆ (extChartAt (𝓡∂ 3) patch.val).target) ∧
      (∀ point, ∃ patch : centers,
        point ∈ (extChartAt (𝓡∂ 3) patch.val).source ∧
        region patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) patch.val point)) ∧
      ∃ subsequence : ℕ → ℕ, StrictMono subsequence ∧ ∃ limit : M → ℝ,
        ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit ∧
        TendstoLocallyUniformly
          (fun index => zeroExtendedNormalize (domain (subsequence index)) (sequence (subsequence index)) 1)
          limit atTop ∧
        (∀ point, Tendsto (fun index => mvfderiv (I := 𝓡∂ 3) (sequence (subsequence index)) point)
          atTop (𝓝 (mvfderiv (I := 𝓡∂ 3) limit point))) ∧
        (∀ patch,
          TendstoUniformlyOn
            (fun index => sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm)
            (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) atTop (region patch) ∧
          TendstoUniformlyOn
            (fun index => fderivWithin ℝ
              (sequence (subsequence index) ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) patch.val).symm) (region patch))
            atTop (region patch)) ∧
        (∀ point : BoundaryPoint M,
          mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = -1) ∧
        Tendsto limit (cocompact M) (𝓝 0) ∧
        (∀ point, |limit point| ≤ tailBound point) ∧
        ∀ point, (𝓡∂ 3).IsInteriorPoint point →
          ∃ chart : SmoothCoordinateChart M, point ∈ chart.chart.source ∧
            ∃ radius > (0 : ℝ), closedBall (chart.chart point) radius ⊆ chart.chart.target ∧
              LocalWeakSol (ball (chart.chart point) radius)
                (weightedInverseMetric (chart.metricInCoordinates data)) (fun _ _ => 0) (fun _ => 0)
                (fun coordinate => Real.sqrt (chart.metricInCoordinates data coordinate).det *
                  data.regularizedLaplacianSource limit coefficient regularizer forcing (chart.chart.symm coordinate))
                (limit ∘ chart.chart.symm) (fun direction => partialD direction (limit ∘ chart.chart.symm)) := by
  obtain ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
      subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate, hnormal, hdecay, hbound⟩ :=
    exists_C1_limit_of_cofinal_scalar_solutions endChart data coefficient regularizer forcing lift
      hcoefficient hregularizer hforcing hlift hregularizerPositive hliftNeumann domain sequence
      hcofinal hregular hequation hneumann tailBound htailContinuous htail htailDecay
  have hselectedRegular (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact,
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence (subsequence index)) point := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hcofinal compact hcompact)] with index hindex
    intro point hpoint
    exact (hregular (subsequence index)).contMDiffAt (mem_interior_iff_mem_nhds.mp (hindex hpoint))
  have hselectedEquation (compact : Set M) (hcompact : IsCompact compact) :
      ∀ᶠ index in atTop, ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (sequence (subsequence index)) point =
          data.regularizedLaplacianSource (sequence (subsequence index)) coefficient regularizer forcing point := by
    filter_upwards [hsubsequence.tendsto_atTop.eventually (hcofinal compact hcompact)] with index hindex
    intro point hpoint hinterior
    exact hequation (subsequence index) point (hindex hpoint) hinterior
  have hweak := interior_localWeakSol_of_regional_C1_limit data (fun patch : centers => patch.val)
    region hcompact htarget hcover (sequence ∘ subsequence) limit coefficient regularizer forcing
    hcoefficient.continuous hregularizer.continuous hforcing.continuous hselectedRegular hselectedEquation
    hlimit (fun patch => (hcoordinate patch).1) (fun patch => (hcoordinate patch).2)
  exact ⟨centers, hcountable, region, hcompact, hconvex, hunique, htarget, hcover,
    subsequence, hsubsequence, limit, hlimit, hlocal, hintrinsic, hcoordinate, hnormal, hdecay, hbound, hweak⟩

end

end JSPPenrose
