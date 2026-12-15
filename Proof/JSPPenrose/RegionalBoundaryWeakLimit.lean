module

public import JSPPenrose.BoundaryRawWeakRestoration
public import JSPPenrose.RegionalC1WeakModels

/-!
Regional convergence of the raw scalars gives the full boundary weak
equation for the same global C1 limit. The coordinate patch is chosen
inside one regional convergence set. Subtracting the scaled fixed lift
produces the homogeneous approximating boundary condition.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

theorem tendstoUniformlyOn_smul_of_compact
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {region : Set E} (hcompact : IsCompact region) {function : E → F}
    (hcontinuous : ContinuousOn function region) {scales : ℕ → ℝ} {scale : ℝ}
    (hscales : Tendsto scales atTop (𝓝 scale)) :
    TendstoUniformlyOn (fun index point => scales index • function point)
      (fun point => scale • function point) atTop region := by
  have hdifference : Tendsto (fun index => scales index - scale) atTop (𝓝 0) := by
    simpa only [sub_self] using
      hscales.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => scale) atTop (𝓝 scale))
  have hzero := tendstoUniformlyOn_smul_zero_of_compact hcompact hcontinuous hdifference
  have hfixed : TendstoUniformlyOn (fun _ : ℕ => fun point => scale • function point)
      (fun point => scale • function point) atTop region := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    exact Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hepsilon
  have hsum := hzero.add hfixed
  change TendstoUniformlyOn
    (fun index point => (scales index - scale) • function point + scale • function point)
    (fun point => (0 : F) + scale • function point) atTop region at hsum
  simpa only [sub_smul, sub_add_cancel, zero_add] using hsum

theorem compact_C1_convergence_sub_scaled_lift
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hunique : UniqueDiffOn ℝ region)
    (raw : ℕ → SpatialPoint → ℝ) (limit lift : SpatialPoint → ℝ)
    (scales : ℕ → ℝ) (scale : ℝ) (hscales : Tendsto scales atTop (𝓝 scale))
    (hlift : ContDiffOn ℝ 1 lift region)
    (hraw : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (raw index) region)
    (hlimit : ContDiffOn ℝ 1 limit region)
    (hvalues : TendstoUniformlyOn raw limit atTop region)
    (hderivatives : TendstoUniformlyOn (fun index => fderivWithin ℝ (raw index) region)
      (fderivWithin ℝ limit region) atTop region) :
    TendstoUniformlyOn (fun index point => raw index point - scales index * lift point)
      (fun point => limit point - scale * lift point) atTop region ∧
    TendstoUniformlyOn
      (fun index => fderivWithin ℝ (fun point => raw index point - scales index * lift point) region)
      (fderivWithin ℝ (fun point => limit point - scale * lift point) region) atTop region := by
  have hscaledValue := tendstoUniformlyOn_smul_of_compact hcompact hlift.continuousOn hscales
  have hscaledDerivative := tendstoUniformlyOn_smul_of_compact hcompact
    (hlift.continuousOn_fderivWithin hunique le_rfl) hscales
  have hvalueLimit : TendstoUniformlyOn
      (fun index point => raw index point - scales index * lift point)
      (fun point => limit point - scale * lift point) atTop region := by
    have hsub := hvalues.sub hscaledValue
    change TendstoUniformlyOn
      (fun index point => raw index point - scales index • lift point)
      (fun point => limit point - scale • lift point) atTop region at hsub
    simpa only [smul_eq_mul] using hsub
  have hderivativeLimit : TendstoUniformlyOn
      (fun index point => fderivWithin ℝ (raw index) region point -
        scales index • fderivWithin ℝ lift region point)
      (fun point => fderivWithin ℝ limit region point - scale • fderivWithin ℝ lift region point)
      atTop region := hderivatives.sub hscaledDerivative
  have hformula (function : SpatialPoint → ℝ) (hfunction : ContDiffOn ℝ 1 function region)
      (scalar : ℝ) (point : SpatialPoint) (hpoint : point ∈ region) :
      fderivWithin ℝ (fun other => function other - scalar * lift other) region point =
        fderivWithin ℝ function region point - scalar • fderivWithin ℝ lift region point := by
    rw [fderivWithin_fun_sub (hunique point hpoint)
      (hfunction.differentiableOn_one point hpoint)
      ((hlift.differentiableOn_one point hpoint).const_mul scalar),
      fderivWithin_const_mul (hunique point hpoint) (hlift.differentiableOn_one point hpoint)]
  refine ⟨hvalueLimit, ?_⟩
  apply (hderivativeLimit.congr_right (fun point hpoint => (hformula limit hlimit scale point hpoint).symm)).congr
  filter_upwards [hraw] with index hindex
  exact fun point hpoint => (hformula (raw index) hindex (scales index) point hpoint).symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem boundary_weak_equations_of_regional_C1_limit_at_scale
    {I : Type*} (data : SmoothInitialData M) (centers : I → M)
    (regions : I → Set SpatialPoint)
    (hcompact : ∀ patch, IsCompact (regions patch))
    (htarget : ∀ patch, regions patch ⊆ (extChartAt (𝓡∂ 3) (centers patch)).target)
    (hcover : ∀ point, ∃ patch,
      point ∈ (extChartAt (𝓡∂ 3) (centers patch)).source ∧
      regions patch ∈ 𝓝[range (𝓡∂ 3)] (extChartAt (𝓡∂ 3) (centers patch) point))
    (raw : ℕ → M → ℝ) (limit drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1)
    (scales : ℕ → ℝ) (scale : ℝ) (hscales : Tendsto scales atTop (𝓝 scale))
    (hregular : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hequation : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, (𝓡∂ 3).IsInteriorPoint point →
        -data.laplacian (raw index) point =
          data.regularizedLaplacianSource (raw index) drift
            (fun other => scales index * regularizer other) (fun other => scales index * forcing other) point)
    (hneumann : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point : BoundaryPoint M, point.val ∈ compact →
        mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scales index)
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hvalues : ∀ patch, TendstoUniformlyOn
      (fun index => raw index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (regions patch))
    (hderivatives : ∀ patch, TendstoUniformlyOn
      (fun index => fderivWithin ℝ (raw index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (regions patch))
      (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (regions patch))
      atTop (regions patch)) :
    ∀ point : BoundaryPoint M, ∃ patch : BoundaryScalarPatch data, patch.center = point ∧
      ∃ radius > (0 : ℝ),
        closedBall patch.base radius ∩ range (𝓡∂ 3) ⊆ patch.coordinates.target ∧
        let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
          (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
        let source := fun coordinate => Real.sqrt (metric coordinate).det *
          data.regularizedLaplacianSource limit drift
            (fun other => scale * regularizer other) (fun other => scale * forcing other)
            (patch.coordinates.parametrization coordinate)
        ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
          tsupport test ⊆ ball patch.base radius →
          Integrable (fun coordinate : Fin 2 → ℝ =>
            test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
              BoundaryPoint.coordinateBoundaryDensity patch.center data
                (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate)) volume ∧
          IntegrableOn (coordinateWeakResidual
            (fun coordinate row column => weightedInverseMetric metric coordinate column row)
            (fun direction => partialD direction (limit ∘ patch.coordinates.parametrization)) source test)
            (NeumannReflection.upperHalfSpace (0 : SpatialIndex)) volume ∧
          (∫ coordinate in NeumannReflection.upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
            (fun coordinate row column => weightedInverseMetric metric coordinate column row)
            (fun direction => partialD direction (limit ∘ patch.coordinates.parametrization)) source test coordinate) =
              scale * ∫ coordinate : Fin 2 → ℝ,
                test (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) *
                  BoundaryPoint.coordinateBoundaryDensity patch.center data
                    (HalfSpaceClassicalWeakForm.spatialBoundaryPoint 0 coordinate) := by
  intro point
  obtain ⟨cover, hpointSource, hregion⟩ := hcover point.val
  obtain ⟨patch, hpatchCenter⟩ := BoundaryScalarPatch.exists_centered data point
  have hpatchSource : patch.coordinates.center ∈ (extChartAt (𝓡∂ 3) (centers cover)).source := by
    simpa only [BoundaryScalarPatch.coordinates, hpatchCenter] using hpointSource
  have hpatchRegion : regions cover ∈ 𝓝[range (𝓡∂ 3)]
      (extChartAt (𝓡∂ 3) (centers cover) patch.coordinates.center) := by
    simpa only [BoundaryScalarPatch.coordinates, hpatchCenter] using hregion
  obtain ⟨radius, hradius, hinnerTarget, hparametrization, hreverseMaps, hreverse⟩ :=
    patch.coordinates.exists_inner_target_in_extChart_region (centers cover) hpatchSource hpatchRegion
  let compact := closedBall patch.base radius ∩ range (𝓡∂ 3)
  have hcenterCoordinate : patch.coordinates.coordinate patch.coordinates.center = patch.base := by
    change patch.change.symm patch.base = patch.base
    exact patch.inverse_base
  rw [hcenterCoordinate] at hinnerTarget hparametrization hreverseMaps hreverse
  have hcompactTarget : compact ⊆ patch.coordinates.target := by
    exact hinnerTarget
  have hparametrization' : MapsTo patch.coordinates.parametrization compact
      (extChartAt (𝓡∂ 3) (centers cover)).source := by
    exact hparametrization
  have hreverseMaps' : MapsTo (patch.coordinates.reverseTransition (centers cover)) compact (regions cover) := by
    exact hreverseMaps
  have hreverse' : ContDiffOn ℝ 1 (patch.coordinates.reverseTransition (centers cover)) compact := by
    exact hreverse.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hcompactSet : IsCompact compact :=
    (isCompact_closedBall patch.base radius).inter_right (𝓡∂ 3).isClosed_range
  have hcompactUnique : UniqueDiffOn ℝ compact := by
    apply uniqueDiffOn_closedBall_inter_halfSpace _ hradius
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact patch.base_normal.ge
  have hconvergence := patch.coordinates.C1_convergence_from_extChart_region (centers cover)
    compact (regions cover) hcompactSet hcompactUnique hcompactTarget (hcompact cover) (htarget cover)
    hparametrization' hreverseMaps' hreverse' raw limit hregular hlimit (hvalues cover) (hderivatives cover)
  have hparametrizationSmooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1
      patch.coordinates.parametrization compact :=
    (patch.coordinates.parametrization_smooth.mono hcompactTarget).of_le (by simp)
  have hliftCoordinate : ContDiffOn ℝ 1 (lift ∘ patch.coordinates.parametrization) compact :=
    (((hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hparametrizationSmooth).contDiffOn)
  have hlimitCoordinate : ContDiffOn ℝ 1 (limit ∘ patch.coordinates.parametrization) compact :=
    (hlimit.comp_contMDiffOn hparametrizationSmooth).contDiffOn
  let corrected := fun index other => raw index other - scales index * lift other
  let correctedLimit := fun other => limit other - scale * lift other
  have hcorrectedLimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 correctedLimit :=
    hlimit.sub (contMDiff_const.mul (hlift.of_le (by simp)))
  have hcorrectedCoordinate : ContDiffOn ℝ 1 (correctedLimit ∘ patch.coordinates.parametrization) compact :=
    hlimitCoordinate.sub (contDiffOn_const.mul hliftCoordinate)
  have hcorrectedConvergence := compact_C1_convergence_sub_scaled_lift
    compact hcompactSet hcompactUnique
    (fun index => raw index ∘ patch.coordinates.parametrization)
    (limit ∘ patch.coordinates.parametrization) (lift ∘ patch.coordinates.parametrization)
    scales scale hscales hliftCoordinate hconvergence.1 hlimitCoordinate hconvergence.2.1 hconvergence.2.2
  have hcorrectedDerivative : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) compact)
      (fderivWithin ℝ (correctedLimit ∘ patch.coordinates.parametrization) compact) atTop compact := by
    change TendstoUniformlyOn
      (fun index => fderivWithin ℝ (fun coordinate =>
        raw index (patch.coordinates.parametrization coordinate) -
          scales index * lift (patch.coordinates.parametrization coordinate)) compact)
      (fderivWithin ℝ (fun coordinate => limit (patch.coordinates.parametrization coordinate) -
        scale * lift (patch.coordinates.parametrization coordinate)) compact) atTop compact
    exact hcorrectedConvergence.2
  have hmanifoldCompact : IsCompact (patch.coordinates.parametrization '' compact) :=
    hcompactSet.image_of_continuousOn hparametrizationSmooth.continuousOn
  have hpatch : closedBall patch.base radius ∩ {coordinate : SpatialPoint | 0 ≤ coordinate 0} ⊆
      patch.change.source := by
    intro coordinate hcoordinate
    have hcoordinateCompact : coordinate ∈ compact := by
      simpa only [compact, range_modelWithCornersEuclideanHalfSpace] using hcoordinate
    exact patch.closedBall_subset_source
      (closedBall_subset_closedBall patch.radius_le_outerRadius (hcompactTarget hcoordinateCompact).1)
  have hcorrectedRegular : ∀ᶠ index in atTop, ∀ coordinate ∈
      closedBall patch.base radius ∩ {coordinate : SpatialPoint | 0 ≤ coordinate 0},
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (corrected index)
        (patch.coordinates.parametrization coordinate) := by
    filter_upwards [hregular _ hmanifoldCompact] with index hindex
    intro coordinate hcoordinate
    have hcoordinateCompact : coordinate ∈ compact := by
      simpa only [compact, range_modelWithCornersEuclideanHalfSpace] using hcoordinate
    exact (hindex _ ⟨coordinate, hcoordinateCompact, rfl⟩).sub
      (contMDiffAt_const.mul ((hlift.contMDiffAt).of_le (by simp)))
  have hcorrectedEquation : ∀ᶠ index in atTop, ∀ coordinate ∈ ball patch.base radius,
      0 < coordinate 0 →
      -data.laplacian (corrected index) (patch.coordinates.parametrization coordinate) =
        data.regularizedLaplacianSource
          (fun other => corrected index other + scales index * lift other) drift
          (fun other => scales index * regularizer other) (fun other => scales index * forcing other)
          (patch.coordinates.parametrization coordinate) +
        scales index * data.laplacian lift (patch.coordinates.parametrization coordinate) := by
    filter_upwards [hregular _ hmanifoldCompact, hequation _ hmanifoldCompact]
      with index hregularIndex hequationIndex
    intro coordinate hcoordinate hpositive
    have hcoordinateCompact : coordinate ∈ compact := by
      refine ⟨ball_subset_closedBall hcoordinate, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hpositive.le
    have himage : patch.coordinates.parametrization coordinate ∈
        patch.coordinates.parametrization '' compact := ⟨coordinate, hcoordinateCompact, rfl⟩
    exact BoundaryPoint.corrected_regularized_equation_at data (raw index) lift drift regularizer forcing
      (scales index) _ (hregularIndex _ himage) ((hlift.contMDiffAt).of_le (by simp))
      (hequationIndex _ himage (patch.parametrization_isInterior (hcompactTarget hcoordinateCompact) hpositive))
  have hcorrectedNeumann : ∀ᶠ index in atTop, ∀ boundary : BoundaryPoint M,
      boundary.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source →
      (extChartAt (𝓡∂ 3) patch.center.val) boundary.val ∈ ball patch.base radius →
        mvfderiv (I := 𝓡∂ 3) (corrected index) boundary.val (data.boundaryUnitNormal.value boundary) = 0 := by
    filter_upwards [hregular _ hmanifoldCompact, hneumann _ hmanifoldCompact]
      with index hregularIndex hneumannIndex
    intro boundary hboundarySource hboundaryBall
    have himage := patch.boundary_mem_parametrization_image radius compact rfl
      boundary hboundarySource hboundaryBall
    exact BoundaryPoint.corrected_neumann_at data (raw index) lift (scales index) boundary
      ((hregularIndex _ himage).mdifferentiableAt (by norm_num))
      (hlift.mdifferentiableAt (by simp)) (hneumannIndex boundary himage) (hliftNeumann boundary)
  have hrawWeak := BoundaryPoint.restored_sheared_halfSpace_residual_of_C1_limit_at_scale
    patch.center data patch.change patch.formula patch.forward_smooth patch.inverse_smooth
    patch.coefficient_smooth patch.maps_halfSpace patch.base patch.base_normal hradius hpatch
    corrected correctedLimit drift regularizer forcing lift hdrift hregularizer hforcing hlift
    scales scale hscales hcorrectedRegular hcorrectedLimit
    (by simpa only [compact, range_modelWithCornersEuclideanHalfSpace,
      BoundaryScalarPatch.coordinates, BoundaryScalarPatch.coefficient] using hcorrectedCoordinate)
    (by simpa only [compact, range_modelWithCornersEuclideanHalfSpace,
      BoundaryScalarPatch.coordinates, BoundaryScalarPatch.coefficient] using hcorrectedDerivative)
    hcorrectedEquation hcorrectedNeumann hliftNeumann
  refine ⟨patch, hpatchCenter, radius, hradius, hcompactTarget, ?_⟩
  dsimp only
  intro test htest hsupport hsupportBall
  have hrestored := hrawWeak test htest hsupport hsupportBall
  simpa only [correctedLimit, sub_add_cancel, BoundaryScalarPatch.coordinates,
    BoundaryScalarPatch.coefficient] using hrestored

end

end JSPPenrose
