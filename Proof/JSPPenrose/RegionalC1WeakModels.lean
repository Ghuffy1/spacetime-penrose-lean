module

public import JSPPenrose.AnalyticPatchCoordinates
public import JSPPenrose.C1ConvergenceCoordinateTransfer
public import JSPPenrose.C1VanishingLift
public import JSPPenrose.InteriorC1LimitModel
public import JSPPenrose.ShearedWeakCoordinateModel

/-!
Regional C1 convergence in the extended atlas gives the actual local weak
models at all manifold points. Compact intrinsic approximation hypotheses
pass to a smaller interior ball or sheared boundary half-ball. The boundary
unknown is the raw normalized function minus its vanishing Neumann lift.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem scalar_contDiffOn_extChart_of_pointwise
    (center : M) (region : Set SpatialPoint)
    (htarget : region ⊆ (extChartAt (𝓡∂ 3) center).target)
    (function : M → ℝ)
    (hfunction : ∀ point ∈ region,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function ((extChartAt (𝓡∂ 3) center).symm point)) :
    ContDiffOn ℝ 1 (function ∘ (extChartAt (𝓡∂ 3) center).symm) region := by
  intro point hpoint
  exact ((hfunction point hpoint).comp_contMDiffWithinAt point
    (((contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := 1) center).mono htarget)
      point hpoint)).contDiffWithinAt

namespace ScalarAnalyticCoordinates

theorem C1_convergence_from_extChart_region
    (patch : ScalarAnalyticCoordinates M) (center : M)
    (source target : Set SpatialPoint) (hsourceCompact : IsCompact source)
    (hsourceUnique : UniqueDiffOn ℝ source) (_hsourceTarget : source ⊆ patch.target)
    (htargetCompact : IsCompact target) (htarget : target ⊆ (extChartAt (𝓡∂ 3) center).target)
    (hparametrization : MapsTo patch.parametrization source (extChartAt (𝓡∂ 3) center).source)
    (hmap : MapsTo (patch.reverseTransition center) source target)
    (hchange : ContDiffOn ℝ 1 (patch.reverseTransition center) source)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (hregular : ∀ compact : Set M, IsCompact compact → ∀ᶠ index in atTop,
      ∀ point ∈ compact, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) point)
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hvalues : TendstoUniformlyOn (fun index => sequence index ∘ (extChartAt (𝓡∂ 3) center).symm)
      (limit ∘ (extChartAt (𝓡∂ 3) center).symm) atTop target)
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index ∘ (extChartAt (𝓡∂ 3) center).symm) target)
      (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) center).symm) target) atTop target) :
    (∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index ∘ patch.parametrization) source) ∧
      TendstoUniformlyOn (fun index => sequence index ∘ patch.parametrization)
        (limit ∘ patch.parametrization) atTop source ∧
      TendstoUniformlyOn
        (fun index => fderivWithin ℝ (sequence index ∘ patch.parametrization) source)
        (fderivWithin ℝ (limit ∘ patch.parametrization) source) atTop source := by
  have hcompactImage : IsCompact ((extChartAt (𝓡∂ 3) center).symm '' target) :=
    htargetCompact.image_of_continuousOn ((continuousOn_extChartAt_symm center).mono htarget)
  have hsequenceCoordinate : ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (sequence index ∘ (extChartAt (𝓡∂ 3) center).symm) target := by
    filter_upwards [hregular _ hcompactImage] with index hindex
    apply scalar_contDiffOn_extChart_of_pointwise center target htarget
    intro point hpoint
    exact (hindex _ ⟨point, hpoint, rfl⟩).of_le (by norm_num)
  have hlimitCoordinate : ContDiffOn ℝ 1 (limit ∘ (extChartAt (𝓡∂ 3) center).symm) target :=
    scalar_contDiffOn_extChart_region (by norm_num : (1 : ℕ∞ω) ≤ ∞) limit hlimit center htarget
  have hconvergence := C1_convergence_compact_coordinate_transfer source target hsourceCompact hsourceUnique
    (patch.reverseTransition center) hchange hmap
    (fun index => sequence index ∘ (extChartAt (𝓡∂ 3) center).symm)
    (limit ∘ (extChartAt (𝓡∂ 3) center).symm)
    hsequenceCoordinate hlimitCoordinate hvalues hderivatives
  have hsequenceEqual (index : ℕ) := patch.scalar_reverseTransition_eqOn center hparametrization (sequence index)
  have hlimitEqual := patch.scalar_reverseTransition_eqOn center hparametrization limit
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hsequenceCoordinate] with index hindex
    exact (hindex.comp hchange hmap).congr (hsequenceEqual index)
  · apply (hconvergence.1.congr_right (fun point hpoint => (hlimitEqual hpoint).symm)).congr
    exact Eventually.of_forall fun index point hpoint => (hsequenceEqual index hpoint).symm
  · apply (hconvergence.2.congr_right (fun point hpoint =>
      (fderivWithin_congr' hlimitEqual hpoint).symm)).congr
    exact Eventually.of_forall fun index point hpoint =>
      (fderivWithin_congr' (hsequenceEqual index) hpoint).symm

end ScalarAnalyticCoordinates

namespace InteriorScalarPatch

theorem parametrization_isInterior (patch : InteriorScalarPatch M)
    {point : SpatialPoint} (hpoint : point ∈ patch.coordinates.target) :
    (𝓡∂ 3).IsInteriorPoint (patch.coordinates.parametrization point) := by
  apply interiorEuclideanChart_source_subset_interior patch.center
  exact (interiorSmoothCoordinateChart patch.center).chart.map_target
    (patch.closedBall_subset_target (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint))

end InteriorScalarPatch

namespace BoundaryScalarPatch

theorem parametrization_isInterior {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    {point : SpatialPoint} (hpoint : point ∈ patch.coordinates.target) (hpositive : 0 < point 0) :
    (𝓡∂ 3).IsInteriorPoint (patch.coordinates.parametrization point) := by
  have hsource : point ∈ patch.change.source := patch.closedBall_subset_source
    (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1)
  have htarget := patch.maps_halfSpace ⟨hsource, hpoint.2⟩
  have hinterior : patch.change point ∈ interior (range (𝓡∂ 3)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    change 0 < patch.change point 0
    rw [patch.change_normal]
    exact hpositive
  have htargetInterior := BoundaryPoint.mem_interior_target patch.center htarget hinterior
  have hsourceInterior := (interiorSmoothCoordinateChart patch.center.val).chart.map_target htargetInterior
  apply interiorEuclideanChart_source_subset_interior patch.center.val
  change (extChartAt (𝓡∂ 3) patch.center.val).symm
    (BoundaryShear.shearMap 0 patch.coefficient point) ∈
    (interiorEuclideanChart patch.center.val).source
  have hformula : (patch.change : SpatialPoint → SpatialPoint) =
      BoundaryShear.shearMap 0 patch.coefficient := patch.formula
  rw [← hformula]
  exact hsourceInterior

theorem boundary_mem_parametrization_image {data : SmoothInitialData M}
    (patch : BoundaryScalarPatch data) (radius : ℝ)
    (region : Set SpatialPoint)
    (hregion : region = closedBall patch.base radius ∩ range (𝓡∂ 3))
    (point : BoundaryPoint M)
    (hsource : point.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source)
    (hball : (extChartAt (𝓡∂ 3) patch.center.val) point.val ∈ ball patch.base radius) :
    point.val ∈ patch.coordinates.parametrization '' region := by
  let coordinate := (extChartAt (𝓡∂ 3) patch.center.val) point.val
  have hzero : coordinate 0 = 0 := BoundaryPoint.height_on_boundary patch.center point hsource
  have hrange : coordinate ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hzero.ge
  refine ⟨coordinate, ?_, ?_⟩
  · rw [hregion]
    exact ⟨ball_subset_closedBall hball, hrange⟩
  · change (extChartAt (𝓡∂ 3) patch.center.val).symm
      (BoundaryShear.shearMap 0 patch.coefficient coordinate) = point.val
    rw [BoundaryShear.shearMap_fix_interface 0 patch.coefficient coordinate hzero]
    exact (extChartAt (𝓡∂ 3) patch.center.val).left_inv (by simpa only [extChartAt_source] using hsource)

end BoundaryScalarPatch

theorem local_weak_coordinate_models_of_regional_C1_limit
    {I : Type*} (data : SmoothInitialData M) (centers : I → M) (regions : I → Set SpatialPoint)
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
    (scales : ℕ → ℝ) (hscales : Tendsto scales atTop (𝓝 0))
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
    (hlimitNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = 0)
    (hvalues : ∀ patch, TendstoUniformlyOn
      (fun index => raw index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm)
      (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) atTop (regions patch))
    (hderivatives : ∀ patch, TendstoUniformlyOn
      (fun index => fderivWithin ℝ (raw index ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (regions patch))
      (fderivWithin ℝ (limit ∘ (extChartAt (𝓡∂ 3) (centers patch)).symm) (regions patch))
      atTop (regions patch)) :
    ∀ point, ∃ model : WeakComparison.LocalWeakCoordinateModel limit point, model.source = 0 := by
  intro point
  obtain ⟨cover, hpointSource, hregion⟩ := hcover point
  obtain ⟨patch, hcenter, radius, hradius, hinnerCompact, _hinnerConvex, hinnerUnique,
      hinnerTarget, hparametrization, hreverseMaps, hreverse⟩ :=
    exists_local_analytic_patch_in_extChart_region data point (centers cover) hpointSource hregion
  let inner := closedBall (patch.coordinates.coordinate point) radius ∩ patch.coordinates.modelDomain
  have hconvergence := patch.coordinates.C1_convergence_from_extChart_region (centers cover)
    inner (regions cover) hinnerCompact hinnerUnique hinnerTarget (hcompact cover) (htarget cover)
    hparametrization hreverseMaps (hreverse.of_le (by norm_num)) raw limit hregular hlimit
    (hvalues cover) (hderivatives cover)
  have hparamContinuous : ContinuousOn patch.coordinates.parametrization inner :=
    (patch.coordinates.parametrization_smooth.mono hinnerTarget).continuousOn
  have hmanifoldCompact : IsCompact (patch.coordinates.parametrization '' inner) :=
    hinnerCompact.image_of_continuousOn hparamContinuous
  rcases patch with interiorPatch | boundaryPatch
  · have hcenterPoint : interiorPatch.center = point := hcenter
    subst point
    have hinner : inner = closedBall interiorPatch.base radius := by
      change closedBall interiorPatch.base radius ∩ univ = _
      exact inter_univ _
    have hparametrizationCoordinate :
        (ScalarAnalyticPatchLabel.coordinates (data := data) (Sum.inl interiorPatch)).parametrization =
          (interiorSmoothCoordinateChart interiorPatch.center).chart.symm := rfl
    have hballTarget : closedBall interiorPatch.base radius ⊆
        (interiorSmoothCoordinateChart interiorPatch.center).chart.target := by
      intro location hlocation
      have h := hinnerTarget (hinner.symm ▸ hlocation)
      exact interiorPatch.closedBall_subset_target
        (closedBall_subset_closedBall interiorPatch.radius_le_outerRadius h)
    apply SmoothCoordinateChart.interior_weak_model_of_actual_C1_limit
      (interiorSmoothCoordinateChart interiorPatch.center) data raw limit drift regularizer forcing
      interiorPatch.center (mem_interiorSmoothCoordinateChart_source interiorPatch.isInterior)
      (radius := radius / 2) (outerRadius := radius) (by positivity) (by linarith) hballTarget
      hdrift hregularizer hforcing scales hscales
    · filter_upwards [hregular _ hmanifoldCompact] with index hindex
      intro location hlocation
      apply hindex
      exact ⟨location, hinner.symm ▸ hlocation, rfl⟩
    · exact hlimit
    · simpa only [hinner, hparametrizationCoordinate, InteriorScalarPatch.base] using hconvergence.2.2
    · filter_upwards [hequation _ hmanifoldCompact] with index hindex
      intro location hlocation
      have hlocationInner : location ∈ inner := by
        rw [hinner]
        exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hlocation)
      exact hindex _ ⟨location, hlocationInner, rfl⟩
        (interiorPatch.parametrization_isInterior (hinnerTarget hlocationInner))
  · have hcenterPoint : boundaryPatch.center.val = point := hcenter
    subst point
    have hinner : inner = closedBall boundaryPatch.base radius ∩ range (𝓡∂ 3) := by
      change closedBall (boundaryPatch.change.symm boundaryPatch.base) radius ∩ range (𝓡∂ 3) = _
      rw [boundaryPatch.inverse_base]
    have hpatch : closedBall boundaryPatch.base radius ∩ NeumannReflection.closedUpperHalfSpace (0 : SpatialIndex) ⊆
        boundaryPatch.change.source := by
      intro location hlocation
      have hlocationInner : location ∈ inner := by
        rw [hinner, range_modelWithCornersEuclideanHalfSpace]
        exact hlocation
      have h := hinnerTarget hlocationInner
      exact boundaryPatch.closedBall_subset_source
        (closedBall_subset_closedBall boundaryPatch.radius_le_outerRadius h.1)
    let corrected := fun index other => raw index other - scales index * lift other
    have hparametrizationSmooth : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1
        boundaryPatch.coordinates.parametrization inner :=
      (boundaryPatch.coordinates.parametrization_smooth.mono hinnerTarget).of_le (by simp)
    have hliftCoordinate : ContDiffOn ℝ 1 (lift ∘ boundaryPatch.coordinates.parametrization) inner :=
      ((hlift.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hparametrizationSmooth).contDiffOn
    have hcorrectedConvergence := compact_C1_convergence_sub_vanishing_lift inner hinnerCompact hinnerUnique
      (fun index => raw index ∘ boundaryPatch.coordinates.parametrization)
      (fun index => corrected index ∘ boundaryPatch.coordinates.parametrization)
      (limit ∘ boundaryPatch.coordinates.parametrization) (lift ∘ boundaryPatch.coordinates.parametrization)
      scales hscales hliftCoordinate hconvergence.1 (Eventually.of_forall fun _ _ _ => rfl)
      hconvergence.2.1 hconvergence.2.2
    have hparametrizationCoordinate : boundaryPatch.coordinates.parametrization =
        BoundaryPoint.shearParametrization boundaryPatch.center
          (BoundaryShear.boundaryCoefficient 0
            (fun other => (BoundaryPoint.metricInBoundaryCoordinates boundaryPatch.center data other)⁻¹)) := rfl
    apply BoundaryPoint.exists_sheared_local_weak_coordinate_model_of_C1_limit boundaryPatch.center data
      boundaryPatch.change boundaryPatch.formula boundaryPatch.forward_smooth boundaryPatch.inverse_smooth
      boundaryPatch.coefficient_smooth boundaryPatch.maps_halfSpace radius hradius hpatch
      corrected limit drift regularizer forcing lift hdrift hregularizer hforcing hlift scales hscales
    · filter_upwards [hregular _ hmanifoldCompact] with index hindex
      intro location hlocation
      have hlocationInner : location ∈ inner := by
        rw [hinner, range_modelWithCornersEuclideanHalfSpace]
        exact hlocation
      exact (hindex _ ⟨location, hlocationInner, rfl⟩).sub
        (contMDiffAt_const.mul ((hlift.contMDiffAt (x := boundaryPatch.coordinates.parametrization location)).of_le (by simp)))
    · exact hlimit
    · simpa only [hinner, hparametrizationCoordinate, BoundaryScalarPatch.base,
        range_modelWithCornersEuclideanHalfSpace, NeumannReflection.closedUpperHalfSpace] using
        hcorrectedConvergence.2
    · filter_upwards [hregular _ hmanifoldCompact, hequation _ hmanifoldCompact] with index hregularIndex hequationIndex
      intro location hlocation hpositive
      have hlocationInner : location ∈ inner := by
        rw [hinner, range_modelWithCornersEuclideanHalfSpace]
        exact ⟨ball_subset_closedBall hlocation, hpositive.le⟩
      have himage : boundaryPatch.coordinates.parametrization location ∈
          boundaryPatch.coordinates.parametrization '' inner := ⟨location, hlocationInner, rfl⟩
      exact BoundaryPoint.corrected_regularized_equation_at data (raw index) lift drift regularizer forcing
        (scales index) _ (hregularIndex _ himage) ((hlift.contMDiffAt (x := _)).of_le (by simp))
        (hequationIndex _ himage
          (boundaryPatch.parametrization_isInterior (hinnerTarget hlocationInner) hpositive))
    · filter_upwards [hregular _ hmanifoldCompact, hneumann _ hmanifoldCompact] with index hregularIndex hneumannIndex
      intro boundary hboundarySource hboundaryBall
      have himage := boundaryPatch.boundary_mem_parametrization_image radius inner hinner
        boundary hboundarySource hboundaryBall
      exact BoundaryPoint.corrected_neumann_at data (raw index) lift (scales index) boundary
        ((hregularIndex _ himage).mdifferentiableAt (by norm_num))
        (hlift.mdifferentiableAt (by simp)) (hneumannIndex boundary himage) (hliftNeumann boundary)
    · exact hlimitNeumann

end

end JSPPenrose
