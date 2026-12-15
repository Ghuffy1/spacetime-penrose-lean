module

public import JSPPenrose.AnalyticPatchCoordinates
public import JSPPenrose.ShearedScalarFirstJetData
public import JSPPenrose.CorrectedScalarLocalInputs
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Canonical cutoffs apply the actual boundary estimate on an analytic
patch. The stored radius provides room for the H2 and H3 estimates.
The corrected normalized sequence then has the eventual first-jet
bounds used by the countable coordinate cover.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryScalarPatch

variable {data : SmoothInitialData M}

def cutoff (patch : BoundaryScalarPatch data) : ContDiffBump patch.base where
  rIn := 5 * patch.radius
  rOut := 6 * patch.radius
  rIn_pos := by nlinarith [patch.radius_pos]
  rIn_lt_rOut := by nlinarith [patch.radius_pos]

def cutoffRegion (patch : BoundaryScalarPatch data) : Set SpatialPoint :=
  tsupport patch.cutoff ∩ range (𝓡∂ 3)

def cutoffImage (patch : BoundaryScalarPatch data) : Set M :=
  patch.coordinates.parametrization '' patch.cutoffRegion

theorem cutoffRegion_subset_source (patch : BoundaryScalarPatch data) :
    patch.cutoffRegion ⊆ patch.change.source := by
  intro point hpoint
  apply patch.closedBall_subset_source
  have hball : point ∈ closedBall patch.base (6 * patch.radius) := by
    have hsupport : point ∈ tsupport patch.cutoff := hpoint.1
    rw [patch.cutoff.tsupport_eq] at hsupport
    exact hsupport
  exact closedBall_subset_closedBall (show 6 * patch.radius ≤ patch.outerRadius from by
    dsimp only [radius]
    nlinarith [patch.outerRadius_pos]) hball

theorem parametrization_contMDiffOn_cutoffRegion (patch : BoundaryScalarPatch data) :
    ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞ patch.coordinates.parametrization patch.cutoffRegion := by
  have hforward : ContMDiffOn 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) ∞ patch.change
      patch.cutoffRegion :=
    patch.forward_smooth.contMDiffOn.mono patch.cutoffRegion_subset_source
  have hcomposition := (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) patch.center.val).comp
    hforward (fun point hpoint => patch.maps_halfSpace
      ⟨patch.cutoffRegion_subset_source hpoint, hpoint.2⟩)
  simpa only [coordinates, BoundaryPoint.shearParametrization, coefficient, patch.formula] using hcomposition

theorem cutoffImage_isCompact (patch : BoundaryScalarPatch data) : IsCompact patch.cutoffImage := by
  have hcompact : IsCompact patch.cutoffRegion :=
    patch.cutoff.hasCompactSupport.inter_right (𝓡∂ 3).isClosed_range
  exact hcompact.image_of_continuousOn patch.parametrization_contMDiffOn_cutoffRegion.continuousOn

set_option maxHeartbeats 1800000 in
theorem exists_uniform_firstJet_of_lifted_equation
    (patch : BoundaryScalarPatch data) (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0) :
    ∃ constant ≥ (0 : ℝ), ∀ (function : M → ℝ) (scale bound : ℝ),
      0 ≤ bound → |scale| ≤ 1 → scale ≠ 0 →
      (∀ point ∈ tsupport patch.cutoff, 0 ≤ point 0 →
        ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (patch.coordinates.parametrization point)) →
      (∀ point ∈ tsupport patch.cutoff, 0 < point 0 →
        -data.laplacian function (patch.coordinates.parametrization point) =
          data.regularizedLaplacianSource (fun other => function other + scale * lift other)
            drift (fun other => scale * regularizer other) (fun other => scale * forcing other)
            (patch.coordinates.parametrization point) +
              scale * data.laplacian lift (patch.coordinates.parametrization point)) →
      (∀ point : BoundaryPoint M, point.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source →
        (extChartAt (𝓡∂ 3) patch.center.val) point.val ∈ tsupport patch.cutoff →
          mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) →
      (∀ point ∈ patch.cutoffImage, |function point| ≤ bound) →
      (∀ point ∈ patch.coordinates.target,
        ‖scalarFirstJetWithin patch.coordinates.target
          (function ∘ patch.coordinates.parametrization) point‖ ≤ constant * (1 + bound)) ∧
      ∀ first ∈ patch.coordinates.target, ∀ last ∈ patch.coordinates.target,
        dist (fderivWithin ℝ (function ∘ patch.coordinates.parametrization) patch.coordinates.target first)
          (fderivWithin ℝ (function ∘ patch.coordinates.parametrization) patch.coordinates.target last) ≤
            constant * (1 + bound) * dist first last ^ (1 / 2 : ℝ) := by
  have h2 : patch.radius < 2 * patch.radius := by nlinarith [patch.radius_pos]
  have h3 : 2 * patch.radius < 3 * patch.radius := by nlinarith [patch.radius_pos]
  have h4 : 3 * patch.radius < 4 * patch.radius := by nlinarith [patch.radius_pos]
  have h5 : 4 * patch.radius < 5 * patch.radius := by nlinarith [patch.radius_pos]
  have hone : ∀ point ∈ closedBall patch.base (5 * patch.radius), 0 ≤ point 0 → patch.cutoff point = 1 :=
    fun point hpoint _ => patch.cutoff.one_of_mem_closedBall hpoint
  obtain ⟨constant, hconstant, hestimate⟩ :=
    BoundaryPoint.exists_uniform_lifted_sheared_scalar_firstJet_of_smooth_data patch.center data
      patch.change patch.formula patch.forward_smooth patch.inverse_smooth patch.coefficient_smooth
      patch.maps_halfSpace patch.cutoff patch.cutoff.contDiff patch.cutoff.hasCompactSupport
      patch.cutoffRegion_subset_source drift regularizer forcing lift hdrift hregularizer hforcing hlift
      hregularizerNonzero patch.base patch.base_normal patch.radius_pos h2 h3 h4 h5 hone
  refine ⟨constant, hconstant, ?_⟩
  intro function scale bound hbound hscale hscaleNonzero hfunction hequation hneumann hvalue
  exact hestimate function scale bound hbound hscale hscaleNonzero hfunction hequation hneumann
    (fun point hpoint hnonnegative => hvalue _ ⟨point, ⟨hpoint, by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hnonnegative⟩, rfl⟩)

theorem cutoff_boundary_point_mem_image (patch : BoundaryScalarPatch data)
    (point : BoundaryPoint M)
    (hsource : point.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source)
    (hsupport : (extChartAt (𝓡∂ 3) patch.center.val) point.val ∈ tsupport patch.cutoff) :
    point.val ∈ patch.cutoffImage := by
  let coordinate := (extChartAt (𝓡∂ 3) patch.center.val) point.val
  have hzero : coordinate 0 = 0 := BoundaryPoint.height_on_boundary patch.center point hsource
  have hrange : coordinate ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hzero.ge
  refine ⟨coordinate, ⟨hsupport, hrange⟩, ?_⟩
  change (extChartAt (𝓡∂ 3) patch.center.val).symm
    (BoundaryShear.shearMap 0 patch.coefficient coordinate) = point.val
  rw [BoundaryShear.shearMap_fix_interface 0 patch.coefficient coordinate hzero]
  exact (extChartAt (𝓡∂ 3) patch.center.val).left_inv
    (by simpa only [extChartAt_source] using hsource)

set_option maxHeartbeats 1800000 in
theorem exists_eventual_corrected_firstJet
    (patch : BoundaryScalarPatch data) (drift regularizer forcing lift : M → ℝ)
    (hdrift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ drift)
    (hregularizer : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ regularizer)
    (hforcing : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (hregularizerNonzero : ∀ point, regularizer point ≠ 0)
    (raw corrected : ℕ → M → ℝ) (scale : ℕ → ℝ) (bound : ℝ) (hbound : 0 ≤ bound)
    (hscale : ∀ᶠ index in atTop, |scale index| ≤ 1 ∧ scale index ≠ 0)
    (hraw : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (raw index) point)
    (hvalue : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage, |raw index point| ≤ bound)
    (hcorrected : ∀ᶠ index in atTop, ∀ point ∈ patch.cutoffImage,
      corrected index =ᶠ[𝓝 point] fun other => raw index other - scale index * lift other)
    (hequation : ∀ᶠ index in atTop, ∀ point ∈ tsupport patch.cutoff, 0 < point 0 →
      -data.laplacian (raw index) (patch.coordinates.parametrization point) =
        data.regularizedLaplacianSource (raw index) drift
          (fun other => scale index * regularizer other) (fun other => scale index * forcing other)
          (patch.coordinates.parametrization point))
    (hneumann : ∀ᶠ index in atTop, ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source →
      (extChartAt (𝓡∂ 3) patch.center.val) point.val ∈ tsupport patch.cutoff →
        mvfderiv (I := 𝓡∂ 3) (raw index) point.val (data.boundaryUnitNormal.value point) = -scale index)
    (hliftNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point) = -1) :
    ∃ patchBound ≥ (0 : ℝ), ∀ᶠ index in atTop,
      ContDiffOn ℝ 1 (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target ∧
      (∀ point ∈ patch.coordinates.target,
        ‖scalarFirstJetWithin patch.coordinates.target
          (corrected index ∘ patch.coordinates.parametrization) point‖ ≤ patchBound) ∧
      ∀ first ∈ patch.coordinates.target, ∀ last ∈ patch.coordinates.target,
        dist (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target first)
          (fderivWithin ℝ (corrected index ∘ patch.coordinates.parametrization) patch.coordinates.target last) ≤
            patchBound * dist first last ^ (1 / 2 : ℝ) := by
  obtain ⟨correctedBound, hcorrectedBound, hcorrectedValue⟩ :=
    exists_eventual_corrected_bound_on_compact patch.cutoffImage patch.cutoffImage_isCompact lift
      hlift.continuous.continuousOn raw corrected scale bound hbound
      (hscale.mono fun _ hindex => hindex.1) hvalue
      (hcorrected.mono fun _ hindex point hpoint => (hindex point hpoint).eq_of_nhds)
  obtain ⟨constant, hconstant, hestimate⟩ := patch.exists_uniform_firstJet_of_lifted_equation
    drift regularizer forcing lift hdrift hregularizer hforcing hlift hregularizerNonzero
  refine ⟨constant * (1 + correctedBound), by positivity, ?_⟩
  filter_upwards [hscale, hraw, hcorrected, hequation, hneumann, hcorrectedValue]
    with index hscaleIndex hrawIndex hcorrectedIndex hequationIndex hneumannIndex hvalueIndex
  have himage (point : SpatialPoint) (hpoint : point ∈ tsupport patch.cutoff) (hnonnegative : 0 ≤ point 0) :
      patch.coordinates.parametrization point ∈ patch.cutoffImage := by
    refine ⟨point, ⟨hpoint, ?_⟩, rfl⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hnonnegative
  have hregular (point : SpatialPoint) (hpoint : point ∈ tsupport patch.cutoff) (hnonnegative : 0 ≤ point 0) :
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (corrected index) (patch.coordinates.parametrization point) :=
    corrected_contMDiffAt_of_germ (scale index) (hrawIndex _ (himage point hpoint hnonnegative))
      ((hlift.contMDiffAt (x := patch.coordinates.parametrization point)).of_le (by norm_num))
      (hcorrectedIndex _ (himage point hpoint hnonnegative))
  have heq (point : SpatialPoint) (hpoint : point ∈ tsupport patch.cutoff) (hpositive : 0 < point 0) :=
    BoundaryPoint.corrected_regularized_equation_at_of_germ data (raw index) (corrected index)
      lift drift regularizer forcing (scale index) (patch.coordinates.parametrization point)
      (hrawIndex _ (himage point hpoint hpositive.le))
      ((hlift.contMDiffAt (x := patch.coordinates.parametrization point)).of_le (by norm_num))
      (hcorrectedIndex _ (himage point hpoint hpositive.le)) (hequationIndex point hpoint hpositive)
  have hnormal (point : BoundaryPoint M)
      (hsource : point.val ∈ (chartAt (EuclideanHalfSpace 3) patch.center.val).source)
      (hsupport : (extChartAt (𝓡∂ 3) patch.center.val) point.val ∈ tsupport patch.cutoff) :
      mvfderiv (I := 𝓡∂ 3) (corrected index) point.val (data.boundaryUnitNormal.value point) = 0 := by
    have hpoint := patch.cutoff_boundary_point_mem_image point hsource hsupport
    exact BoundaryPoint.corrected_neumann_at_of_germ data (raw index) (corrected index) lift
      (scale index) point ((hrawIndex _ hpoint).mdifferentiableAt (by norm_num))
      (hlift.mdifferentiableAt (by simp)) (hcorrectedIndex _ hpoint)
      (hneumannIndex point hsource hsupport) (hliftNeumann point)
  have hresult := hestimate (corrected index) (scale index) correctedBound hcorrectedBound
    hscaleIndex.1 hscaleIndex.2 hregular heq hnormal hvalueIndex
  have htargetCutoff : patch.coordinates.target ⊆ patch.cutoffRegion := by
    intro point hpoint
    refine ⟨?_, hpoint.2⟩
    rw [patch.cutoff.tsupport_eq]
    exact closedBall_subset_closedBall (show patch.radius ≤ 6 * patch.radius from by
      nlinarith [patch.radius_pos]) hpoint.1
  have hscalar : ContDiffOn ℝ 1 (corrected index ∘ patch.coordinates.parametrization)
      patch.coordinates.target := by
    intro point hpoint
    have hpointCutoff := htargetCutoff hpoint
    have hnonnegative : 0 ≤ point 0 := by
      simpa only [range_modelWithCornersEuclideanHalfSpace, Set.mem_ofPred_eq] using hpointCutoff.2
    have hsmooth := BoundaryPoint.shearScalar_contDiffWithinAt_two patch.center patch.coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (corrected index)
      ((patch.coefficient_smooth point (patch.cutoffRegion_subset_source hpointCutoff)).contDiffAt
        (patch.change.open_source.mem_nhds (patch.cutoffRegion_subset_source hpointCutoff)))
      (by
        have hformula : (patch.change : SpatialPoint → SpatialPoint) =
            BoundaryShear.shearMap 0 patch.coefficient := patch.formula
        rw [← hformula]
        exact patch.maps_halfSpace
          ⟨patch.cutoffRegion_subset_source hpointCutoff, hpointCutoff.2⟩)
      (hregular point hpointCutoff.1 hnonnegative)
    exact (hsmooth.of_le (by norm_num)).mono (by
      intro other hother
      exact hother.2)
  exact ⟨hscalar, hresult.1, hresult.2⟩

end BoundaryScalarPatch

end

end JSPPenrose
