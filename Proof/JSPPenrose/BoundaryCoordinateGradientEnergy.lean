module

public import JSPPenrose.IntrinsicCoordinateEnergy
public import JSPPenrose.ShearedScalarSourceGeometry
public import JSPPenrose.BoundaryGeneratorGraph
public import JSPPenrose.AnalyticChartMeasureDomination
public import JSPPenrose.CoordinateWeakSourceH1

/-!
On the strict upper side of a fixed sheared boundary chart, the actual
coordinate gradient is bounded by the intrinsic gradient. The metric
coercivity constant is selected before the scalar function. No reflected
smoothness or boundary condition on that function is used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped Topology ContDiff Manifold ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

theorem exists_uniform_coordinate_gradient_square_comparison
    (patch : BoundaryScalarPatch data) (radius : ℝ)
    (hradius : 0 ≤ radius) (houter : radius ≤ patch.outerRadius) :
    ∃ constant : ℝ, 0 < constant ∧
      ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
        ∀ point ∈ closedBall patch.base radius ∩ upperHalfSpace (0 : SpatialIndex),
          ‖gradient (function ∘ patch.coordinates.parametrization) point‖ ^ 2 ≤
            constant * data.tangentNorm (patch.coordinates.parametrization point)
              (data.gradient function (patch.coordinates.parametrization point)) ^ 2 := by
  let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hnonempty : compact.Nonempty := by
    refine ⟨patch.base, mem_closedBall_self hradius, ?_⟩
    change 0 ≤ patch.base 0
    exact patch.base_normal.ge
  have hsource (point : SpatialPoint) (hpoint : point ∈ compact) : point ∈ patch.change.source :=
    patch.closedBall_subset_source (closedBall_subset_closedBall houter hpoint.1)
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffAt ℝ ∞ patch.coefficient point :=
    (patch.coefficient_smooth point (hsource point hpoint)).contDiffAt
      (patch.change.open_source.mem_nhds (hsource point hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 patch.coefficient point ∈
        (extChartAt (𝓡∂ 3) patch.center.val).target := by
    rw [BoundaryScalarPatch.coefficient, ← patch.formula]
    apply patch.maps_halfSpace
    refine ⟨hsource point hpoint, ?_⟩
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hmetric : ContinuousOn metric compact := by
    intro point hpoint
    have h := BoundaryPoint.pulledBackBoundaryMetric_contDiffWithinAt patch.center data
      patch.coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
      (hregular point hpoint) (htarget point hpoint)
    apply h.continuousWithinAt.mono
    intro other hother
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hother.2
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    BoundaryPoint.pulledBackBoundaryMetric_posDef patch.center data patch.coefficient
      (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart patch.coefficient patch.change
        patch.formula patch.forward_smooth patch.inverse_smooth (hsource point hpoint)
        ((hregular point hpoint).differentiableAt (by simp)))
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) compact :=
    tensorInverse_continuousOn hmetric (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hprincipal : ContinuousOn (coordinatePrincipal metric) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverse
  obtain ⟨ellipticity, hellipticity, hcoercive⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (coordinatePrincipal metric) compact hcompact hnonempty hprincipal
    (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
    (fun point hpoint vector hvector => coordinatePrincipal_positive (hpositive point hpoint) vector hvector)
  refine ⟨ellipticity⁻¹, inv_pos.mpr hellipticity, ?_⟩
  intro function hfunction point hpoint
  have hcompactPoint : point ∈ compact := by
    refine ⟨hpoint.1, ?_⟩
    change 0 ≤ point 0
    exact (show 0 < point 0 from hpoint.2).le
  let chart := (interiorSmoothCoordinateChart patch.center.val).changeCoordinates
    patch.change patch.forward_smooth patch.inverse_smooth
  have hchartTarget : point ∈ chart.chart.target := by
    refine ⟨hsource point hcompactPoint, ?_⟩
    apply BoundaryPoint.mem_interior_target patch.center
    · change patch.change point ∈ (extChartAt (𝓡∂ 3) patch.center.val).target
      rw [patch.formula]
      exact htarget point hcompactPoint
    · rw [interior_range_modelWithCornersEuclideanHalfSpace]
      change 0 < patch.change point 0
      rw [patch.change_normal]
      exact hpoint.2
  have hinverseFormula : (chart.chart.symm : SpatialPoint → M) = patch.coordinates.parametrization := by
    rw [SmoothCoordinateChart.changeCoordinates_inverse, patch.formula]
    rfl
  have hmetricFormula : chart.metricInCoordinates data point = metric point :=
    BoundaryPoint.shearedInterior_metric patch.center data patch.coefficient patch.change
      patch.formula patch.forward_smooth patch.inverse_smooth hchartTarget
      ((hregular point hcompactPoint).differentiableAt (by simp))
  have h := chart.coordinate_gradient_square_le_of_ellipticity data function
    (hfunction.mdifferentiableAt (by simp)) hchartTarget hellipticity (by
      intro vector
      have hbound := hcoercive.coercive point hcompactPoint vector
      unfold coordinatePrincipal
      rw [hmetricFormula]
      exact hbound)
  change ‖gradient (function ∘ (chart.chart.symm : SpatialPoint → M)) point‖ ^ 2 ≤
    ellipticity⁻¹ * data.tangentNorm (chart.chart.symm point)
      (data.gradient function (chart.chart.symm point)) ^ 2 at h
  have hinversePoint : (chart.chart.symm point : M) =
      patch.coordinates.parametrization point := congrFun hinverseFormula point
  rw [hinversePoint] at h
  simpa only [hinverseFormula] using h

theorem exists_smaller_patch_parametrization_in_neighborhood
    (patch : BoundaryScalarPatch data) (neighborhood : Set M)
    (hneighborhood : neighborhood ∈ 𝓝 patch.center.val) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
        smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
        smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
        3 * smaller.radius ≤ patch.radius ∧
        MapsTo smaller.coordinates.parametrization
          (closedBall smaller.base (3 * smaller.radius) ∩ range (𝓡∂ 3)) neighborhood := by
  obtain ⟨radius, hradius, _hsubset, hmaps⟩ :=
    patch.coordinates.exists_inner_target_in_neighborhood neighborhood hneighborhood
  have hcenter : patch.coordinates.coordinate patch.center.val = patch.base := by
    change patch.change.symm patch.base = patch.base
    exact patch.inverse_base
  change MapsTo patch.coordinates.parametrization
    (closedBall (patch.coordinates.coordinate patch.center.val) radius ∩ range (𝓡∂ 3))
    neighborhood at hmaps
  rw [hcenter] at hmaps
  let outer := min patch.radius radius
  have houter : 0 < outer := lt_min patch.radius_pos hradius
  let smaller : BoundaryScalarPatch data :=
    { patch with
      outerRadius := outer
      outerRadius_pos := houter
      closedBall_subset_source :=
        (closedBall_subset_closedBall ((min_le_left _ _).trans patch.radius_le_outerRadius)).trans
          patch.closedBall_subset_source }
  have hsmall : 3 * smaller.radius ≤ patch.radius := by
    change 3 * (min patch.radius radius / 8) ≤ patch.radius
    nlinarith [min_le_left patch.radius radius, houter]
  refine ⟨smaller, rfl, rfl, rfl, rfl, hsmall, ?_⟩
  intro point hpoint
  apply hmaps
  refine ⟨?_, hpoint.2⟩
  apply closedBall_subset_closedBall (show 3 * smaller.radius ≤ radius from ?_) hpoint.1
  change 3 * (min patch.radius radius / 8) ≤ radius
  nlinarith [min_le_right patch.radius radius, houter]

section Integral

variable [T2Space M]

local instance boundaryCoordinateEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryCoordinateEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem coordinate_gradient_square_integral_le_of_inverse_measure_bound
    (patch : BoundaryScalarPatch data) (radius : ℝ)
    (hradius : 0 < radius) (houter : radius ≤ patch.outerRadius)
    (inverse : SpatialPoint → M) (hinverse : Measurable inverse)
    (hinverseEq : ∀ point ∈ ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex),
      inverse point = patch.coordinates.parametrization point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map inverse
        (volume.restrict (ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex))) ≤
      measureBound • data.volume) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
        HasCompactSupport function →
        (∫ point in ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex),
          ‖gradient (function ∘ patch.coordinates.parametrization) point‖ ^ 2) ≤
          constant * ∫ point, data.tangentNorm point (data.gradient function point) ^ 2
            ∂data.volume := by
  obtain ⟨gradientBound, hgradientBound, hcomparison⟩ :=
    patch.exists_uniform_coordinate_gradient_square_comparison radius hradius.le houter
  refine ⟨gradientBound * measureBound.toReal,
    mul_nonneg hgradientBound.le ENNReal.toReal_nonneg, ?_⟩
  intro function hfunction hsupport
  let region := ball patch.base radius ∩ upperHalfSpace (0 : SpatialIndex)
  let compact := closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let scalar := function ∘ patch.coordinates.parametrization
  let intrinsic := fun point => data.tangentNorm point (data.gradient function point) ^ 2
  have hregion : MeasurableSet region :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point 0
    exact (show 0 < point 0 from hpoint.2).le
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hbaseRange : patch.base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact patch.base_normal.ge
  have hunique : UniqueDiffOn ℝ compact := by
    simpa only [compact, closedUpperHalfSpace, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  have hsmooth : ContDiffOn ℝ 1 scalar compact := by
    intro point hpoint
    have hsource := patch.closedBall_subset_source (closedBall_subset_closedBall houter hpoint.1)
    have hshear := (patch.coefficient_smooth point hsource).contDiffAt
      (patch.change.open_source.mem_nhds hsource)
    have htarget : BoundaryShear.shearMap 0 patch.coefficient point ∈
        (extChartAt (𝓡∂ 3) patch.center.val).target := by
      rw [BoundaryScalarPatch.coefficient, ← patch.formula]
      apply patch.maps_halfSpace
      refine ⟨hsource, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hpoint.2
    have h := BoundaryPoint.shearScalar_contDiffWithinAt_two patch.center patch.coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) function hshear htarget
      ((hfunction.contMDiffAt (x := patch.coordinates.parametrization point)).of_le (by simp))
    exact ((h.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).mono (by
      intro other hother
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hother.2))
  let derivative := fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
    (fderivWithin ℝ scalar compact point)
  have hderivative : ContinuousOn derivative compact :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.toContinuousLinearEquiv.continuous.comp_continuousOn
      (hsmooth.continuousOn_fderivWithin hunique le_rfl)
  have hderivativeMem : MemLp derivative 2 (volume.restrict region) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hregion hcompact hsubset hderivative 2
  have hderivativeEq : derivative =ᵐ[volume.restrict region] gradient scalar := by
    filter_upwards [ae_restrict_mem hregion] with point hpoint
    have hneighborhood : compact ∈ 𝓝 point :=
      inter_mem (closedBall_mem_nhds_of_mem hpoint.1) (closedUpperHalfSpace_mem_nhds 0 hpoint.2)
    change (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderivWithin ℝ scalar compact point) =
      (InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar point)
    rw [fderivWithin_of_mem_nhds hneighborhood]
  have hgradientMem : MemLp (gradient scalar) 2 (volume.restrict region) :=
    hderivativeMem.ae_eq hderivativeEq
  have hgradientIntegral := (memLp_two_iff_integrable_sq_norm hgradientMem.aestronglyMeasurable).mp hgradientMem
  have hintrinsic : Integrable intrinsic data.volume := data.gradient_square_integrable function hfunction hsupport
  have hscaled := hintrinsic.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hpullback : Integrable (fun point => intrinsic (inverse point)) (volume.restrict region) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hinverse
  have hmapIntegral : (∫ point in region, intrinsic (inverse point)) ≤
      measureBound.toReal * ∫ point, intrinsic point ∂data.volume := by
    calc
      _ = ∫ point, intrinsic point ∂Measure.map inverse (volume.restrict region) :=
        (integral_map hinverse.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, intrinsic point ∂measureBound • data.volume :=
        integral_mono_measure hdomination (Eventually.of_forall fun point => sq_nonneg _) hscaled
      _ = _ := by
        rw [integral_smul_measure]
        rfl
  calc
    _ ≤ ∫ point in region, gradientBound * intrinsic (inverse point) := by
      apply integral_mono_ae hgradientIntegral (hpullback.const_mul gradientBound)
      filter_upwards [ae_restrict_mem hregion] with point hpoint
      rw [hinverseEq point hpoint]
      exact hcomparison function hfunction point ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩
    _ = gradientBound * ∫ point in region, intrinsic (inverse point) := integral_const_mul _ _
    _ ≤ gradientBound * (measureBound.toReal * ∫ point, intrinsic point ∂data.volume) :=
      mul_le_mul_of_nonneg_left hmapIntegral hgradientBound.le
    _ = _ := by ring

theorem exists_smaller_patch_gradient_energy_bound
    (patch : BoundaryScalarPatch data) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
        smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
        smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
        ∃ constant : ℝ, 0 ≤ constant ∧
          ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
            HasCompactSupport function →
            (∫ point in ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex),
              ‖gradient (function ∘ smaller.coordinates.parametrization) point‖ ^ 2) ≤
              constant * ∫ point, data.tangentNorm point (data.gradient function point) ^ 2
                ∂data.volume := by
  obtain ⟨neighborhood, hopen, hcenter, hdomain, forward, reverse, hforward, _hreverse,
    coordinate, inverse, _hcoordinate, hinverse, _hcoordinateEq, hinverseEq,
    _hforwardMap, hinverseMap⟩ := patch.exists_local_measure_dominations
  obtain ⟨smaller, hsameCenter, hsameChange, hsameCoordinate, hsameParametrization,
    hsmall, hmaps⟩ := patch.exists_smaller_patch_parametrization_in_neighborhood neighborhood
      (hopen.mem_nhds hcenter)
  have hbase : smaller.base = patch.base := by
    unfold base
    rw [hsameCenter]
  let region := ball smaller.base (3 * smaller.radius) ∩ upperHalfSpace (0 : SpatialIndex)
  have htarget : region ⊆ patch.coordinates.coordinate '' neighborhood := by
    intro point hpoint
    have hhalf : point ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < point 0 from hpoint.2).le
    have htargetOld : point ∈ patch.coordinates.target := by
      refine ⟨?_, hhalf⟩
      apply closedBall_subset_closedBall hsmall
      rw [← hbase]
      exact ball_subset_closedBall hpoint.1
    have hparam : smaller.coordinates.parametrization point ∈ neighborhood :=
      hmaps ⟨ball_subset_closedBall hpoint.1, hhalf⟩
    refine ⟨smaller.coordinates.parametrization point, hparam, ?_⟩
    rw [hsameParametrization]
    exact patch.coordinates.coordinate_parametrization point htargetOld
  have hinverseRegion : ∀ point ∈ region, inverse point = smaller.coordinates.parametrization point := by
    intro point hpoint
    rw [hsameParametrization]
    exact hinverseEq point (htarget hpoint)
  have hdomination : Measure.map inverse (volume.restrict region) ≤ forward • data.volume := by
    calc
      _ ≤ Measure.map inverse (volume.restrict (patch.coordinates.coordinate '' neighborhood)) :=
        Measure.map_mono (Measure.restrict_mono htarget le_rfl) hinverse
      _ ≤ forward • data.volume.restrict neighborhood := hinverseMap
      _ ≤ forward • data.volume := by
        gcongr
        exact Measure.restrict_le_self
  obtain ⟨constant, hconstant, hbound⟩ := smaller.coordinate_gradient_square_integral_le_of_inverse_measure_bound
    (3 * smaller.radius) (mul_pos (by norm_num) smaller.radius_pos)
    (by dsimp only [radius]; nlinarith [smaller.outerRadius_pos])
    inverse hinverse hinverseRegion forward hforward hdomination
  exact ⟨smaller, hsameCenter, hsameChange, hsameCoordinate, hsameParametrization,
    constant, hconstant, hbound⟩

end Integral

end

end JSPPenrose.BoundaryScalarPatch
