module

public import JSPPenrose.BoundaryGeneratorEnergy

/-!
On a compactly supported piece inside a boundary chart, intrinsic
energy is controlled by the reflected generator graph. The radial
cutoff is one on that piece. The chart measure domination removes the
flat face, and the inverse metric bounds the intrinsic gradient on the
strict upper side. Both norm comparisons use the same actual patch.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding
open JSPPenrose.NeumannReflection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M} {domain : Set M}

def boundaryGeneratorDensity (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) (point : SpatialPoint) : ℝ :=
  boundaryGeneratorValue patch cutoff function point ^ 2 +
    ∑ direction : SpatialIndex, boundaryGeneratorGradient patch cutoff function direction point ^ 2

theorem boundaryGeneratorDensity_nonneg (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) (point : SpatialPoint) :
    0 ≤ boundaryGeneratorDensity patch cutoff function point :=
  add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg (s := (Finset.univ : Finset SpatialIndex)) (fun _ _ => sq_nonneg _))

theorem boundaryGeneratorDensity_integrable (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    Integrable (boundaryGeneratorDensity patch cutoff function) volume := by
  obtain ⟨hvalue, hgradient, _⟩ := boundaryGenerator_L2_and_weak patch cutoff hcutoff function
  have hv : MemLp (boundaryGeneratorValue patch cutoff function) 2 volume := by
    simpa only [Measure.restrict_univ] using hvalue
  have hg (direction : SpatialIndex) :
      MemLp (boundaryGeneratorGradient patch cutoff function direction) 2 volume := by
    simpa only [Measure.restrict_univ] using hgradient direction
  exact hv.integrable_sq.add
    (integrable_finsetSum (Finset.univ : Finset SpatialIndex) (fun direction _ =>
      (hg direction).integrable_sq))

theorem boundaryGeneratorGraph_norm_sq_eq_density_integral
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff)
    (function : smoothGenerators domain) :
    ‖boundaryGeneratorGraph patch cutoff hcutoff function‖ ^ 2 =
      ∫ point, boundaryGeneratorDensity patch cutoff function point := by
  let graph := boundaryGeneratorGraph patch cutoff hcutoff function
  obtain ⟨hvalue, hgradient, _⟩ := boundaryGenerator_L2_and_weak patch cutoff hcutoff function
  have hv : MemLp (boundaryGeneratorValue patch cutoff function) 2 volume := by
    simpa only [Measure.restrict_univ] using hvalue
  have hg (direction : SpatialIndex) :
      MemLp (boundaryGeneratorGradient patch cutoff function direction) 2 volume := by
    simpa only [Measure.restrict_univ] using hgradient direction
  have hvalueIntegral : ‖graph 0‖ ^ 2 =
      ∫ point, boundaryGeneratorValue patch cutoff function point ^ 2 := by
    have hnorm := L2.norm_sq_eq_integral_sq (graph 0)
    rw [hnorm]
    simp only [Measure.restrict_univ]
    apply integral_congr_ae
    have hequal : (graph 0 : SpatialPoint → ℝ) =ᵐ[volume]
        boundaryGeneratorValue patch cutoff function := by
      simpa only [Measure.restrict_univ] using
        boundaryGeneratorGraph_value_ae patch cutoff hcutoff function
    exact hequal.mono fun point hpoint => congrArg (fun value : ℝ => value ^ 2) hpoint
  have hgradientIntegral (direction : SpatialIndex) : ‖graph direction.succ‖ ^ 2 =
      ∫ point, boundaryGeneratorGradient patch cutoff function direction point ^ 2 := by
    rw [L2.norm_sq_eq_integral_sq]
    simp only [Measure.restrict_univ]
    apply integral_congr_ae
    have hequal : (graph direction.succ : SpatialPoint → ℝ) =ᵐ[volume]
        boundaryGeneratorGradient patch cutoff function direction := by
      simpa only [Measure.restrict_univ] using
        boundaryGeneratorGraph_partial_ae patch cutoff hcutoff function direction
    exact hequal.mono fun point hpoint => congrArg (fun value : ℝ => value ^ 2) hpoint
  rw [H1amb.norm_sq_eq]
  change ‖graph 0‖ ^ 2 + (∑ direction : SpatialIndex, ‖graph direction.succ‖ ^ 2) = _
  rw [hvalueIntegral]
  simp_rw [hgradientIntegral]
  symm
  exact (integral_add hv.integrable_sq
    (integrable_finsetSum (Finset.univ : Finset SpatialIndex)
      (fun direction _ => (hg direction).integrable_sq))).trans (by
        rw [integral_finsetSum (Finset.univ : Finset SpatialIndex)
          (fun direction _ => (hg direction).integrable_sq)])

theorem boundaryGeneratorDensity_eq_on_inner_upper_ball
    (patch : BoundaryScalarPatch data) (cutoff : M → ℝ)
    (function : smoothGenerators domain) {point : SpatialPoint}
    (hpoint : point ∈ ball patch.base patch.radius ∩ upperHalfSpace (0 : SpatialIndex)) :
    boundaryGeneratorDensity patch cutoff function point =
      coordinateH1Density (boundaryCoordinateScalar patch cutoff function) point := by
  let radial := boundaryGraphCutoff patch
  have hradial : radial =ᶠ[𝓝 point] (1 : SpatialPoint → ℝ) :=
    radial.eventuallyEq_one_of_mem_ball hpoint.1
  have hradialValue : radial point = 1 := hradial.self_of_nhds
  have hradialPartial (direction : SpatialIndex) : partialD direction radial point = 0 := by
    unfold partialD
    rw [hradial.fderiv_eq]
    change (fderiv ℝ (fun _ : SpatialPoint => (1 : ℝ)) point) _ = 0
    rw [fderiv_const_apply]
    rfl
  have hvalue : boundaryGeneratorValue patch cutoff function point =
      boundaryCoordinateScalar patch cutoff function point := by
    have htarget : point ∈ patch.coordinates.target := by
      refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact (show 0 < point 0 from hpoint.2).le
    exact boundaryGeneratorValue_on_target patch cutoff function htarget
  have hgradient (direction : SpatialIndex) :
      boundaryGeneratorGradient patch cutoff function direction point =
        partialD direction (boundaryCoordinateScalar patch cutoff function) point := by
    simp only [boundaryGeneratorGradient, gradientExtension,
      signedExtension_of_nonneg 0 _ _ (show 0 ≤ point 0 from (show 0 < point 0 from hpoint.2).le),
      show boundaryGraphCutoff patch point = 1 from hradialValue,
      show partialD direction (boundaryGraphCutoff patch) point = 0 from hradialPartial direction,
      one_mul, zero_mul, add_zero]
  unfold boundaryGeneratorDensity coordinateH1Density
  rw [hvalue, EuclideanSpace.real_norm_sq_eq]
  congr 1
  apply Finset.sum_congr rfl
  intro direction _
  rw [hgradient direction]
  have h := gradient_coordinate_apply (boundaryCoordinateScalar patch cutoff function) point direction
  change gradient (boundaryCoordinateScalar patch cutoff function) point direction =
    partialD direction (boundaryCoordinateScalar patch cutoff function) point at h
  rw [h]

end

end JSPPenrose.ManifoldMixedGraph

namespace JSPPenrose.BoundaryScalarPatch

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold ENNReal RealInnerProductSpace
  Matrix.Norms.Elementwise
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

theorem exists_uniform_intrinsic_H1_density_comparison
    (patch : BoundaryScalarPatch data) :
    ∃ constant : ℝ, 1 ≤ constant ∧
      ∀ (function : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function →
        ∀ point ∈ closedBall patch.base patch.radius ∩ upperHalfSpace (0 : SpatialIndex),
          data.scalarH1Density function (patch.coordinates.parametrization point) ≤
            constant * coordinateH1Density (function ∘ patch.coordinates.parametrization) point := by
  let metric := BoundaryShear.pulledBackMetric 0 patch.coefficient
    (BoundaryPoint.metricInBoundaryCoordinates patch.center data)
  let compact := closedBall patch.base patch.radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hcompact : IsCompact compact := (isCompact_closedBall patch.base patch.radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsource (point : SpatialPoint) (hpoint : point ∈ compact) : point ∈ patch.change.source :=
    patch.closedBall_subset_source
      (closedBall_subset_closedBall patch.radius_le_outerRadius hpoint.1)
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
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hprincipal
  refine ⟨max 1 bound, le_max_left _ _, ?_⟩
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
  have hidentity := chart.gradientNorm_sq_eq_coordinate_inner_at data function hchartTarget
    (hfunction.mdifferentiableAt (by simp))
  rw [hinverseFormula] at hidentity
  unfold coordinatePrincipal at hidentity
  rw [hmetricFormula] at hidentity
  have hgradient : data.tangentNorm (patch.coordinates.parametrization point)
      (data.gradient function (patch.coordinates.parametrization point)) ^ 2 ≤
        bound * ‖gradient (function ∘ patch.coordinates.parametrization) point‖ ^ 2 := by
    rw [hidentity]
    calc
      _ ≤ ‖coordinatePrincipal metric point (gradient (function ∘ patch.coordinates.parametrization) point)‖ *
          ‖gradient (function ∘ patch.coordinates.parametrization) point‖ := real_inner_le_norm _ _
      _ ≤ (‖coordinatePrincipal metric point‖ *
          ‖gradient (function ∘ patch.coordinates.parametrization) point‖) *
            ‖gradient (function ∘ patch.coordinates.parametrization) point‖ :=
        mul_le_mul_of_nonneg_right ((coordinatePrincipal metric point).le_opNorm _) (norm_nonneg _)
      _ = ‖coordinatePrincipal metric point‖ *
          ‖gradient (function ∘ patch.coordinates.parametrization) point‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbound point hcompactPoint) (sq_nonneg _)
  unfold SmoothInitialData.scalarH1Density coordinateH1Density
  dsimp only [Function.comp_apply]
  rw [mul_add]
  exact add_le_add
    (by nlinarith [le_max_left (1 : ℝ) bound,
      sq_nonneg (function (patch.coordinates.parametrization point))])
    (hgradient.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

section Integral

variable [T2Space M]

local instance boundaryReverseEnergyMeasurableSpace : MeasurableSpace M := borel M
local instance boundaryReverseEnergyBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_intrinsic_localized_energy_bound_of_coordinate_measure_bound
    (patch : BoundaryScalarPatch data) (neighborhood : Set M)
    (hopen : IsOpen neighborhood) (hsubset : neighborhood ⊆ patch.coordinates.domain)
    (coordinate : M → SpatialPoint) (hcoordinate : Measurable coordinate)
    (hcoordinateEq : ∀ point ∈ neighborhood, coordinate point = patch.coordinates.coordinate point)
    (measureBound : ℝ≥0∞) (hmeasureBound : measureBound ≠ ⊤)
    (hdomination : Measure.map coordinate (data.volume.restrict neighborhood) ≤
      measureBound • (volume : Measure SpatialPoint)) :
    ∃ constant : ℝ, 0 ≤ constant ∧
      ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff),
        HasCompactSupport cutoff → tsupport cutoff ⊆ neighborhood →
          ∀ (domain : Set M) (function : smoothGenerators domain),
            data.scalarH1Energy (localizedScalar cutoff function) ≤
              constant * ‖boundaryGeneratorGraph patch cutoff hcutoff function‖ ^ 2 := by
  obtain ⟨metricBound, hmetricBound, hmetric⟩ := patch.exists_uniform_intrinsic_H1_density_comparison
  have hmetricNonnegative : 0 ≤ metricBound := zero_le_one.trans hmetricBound
  refine ⟨metricBound * measureBound.toReal,
    mul_nonneg hmetricNonnegative ENNReal.toReal_nonneg, ?_⟩
  intro cutoff hcutoff hcompact hsubordinate domain function
  let density := boundaryGeneratorDensity patch cutoff function
  have hdensity := boundaryGeneratorDensity_integrable patch cutoff hcutoff function
  have hscaled := hdensity.smul_measure hmeasureBound
  have hmapped := hscaled.mono_measure hdomination
  have hpullback : Integrable (fun point => density (coordinate point))
      (data.volume.restrict neighborhood) := by
    simpa only [Function.comp_def] using hmapped.comp_measurable hcoordinate
  have hinterface : ∀ᵐ point : SpatialPoint ∂volume, point (0 : SpatialIndex) ≠ 0 := by
    apply ae_iff.mpr
    simpa only [not_not] using volume_interface (0 : SpatialIndex)
  have hinterfaceMap : ∀ᵐ point : SpatialPoint
      ∂Measure.map coordinate (data.volume.restrict neighborhood), point (0 : SpatialIndex) ≠ 0 :=
    (Measure.ae_smul_measure hinterface measureBound).filter_mono (ae_mono hdomination)
  have hinterfacePullback := ae_of_ae_map hcoordinate.aemeasurable hinterfaceMap
  have hintrinsic := data.scalarH1Density_integrable (localizedScalar cutoff function)
    (localizedScalar_contMDiff cutoff hcutoff function)
    (localizedScalar_hasCompactSupport cutoff hcompact function)
  have hpointwise : ∀ᵐ point ∂data.volume.restrict neighborhood,
      data.scalarH1Density (localizedScalar cutoff function) point ≤
        metricBound * density (coordinate point) := by
    filter_upwards [ae_restrict_mem hopen.measurableSet, hinterfacePullback] with point hpoint hnonzero
    have hdomain := hsubset hpoint
    have htarget := patch.coordinates.coordinate_mapsTo hdomain
    have hcoordinatePoint := hcoordinateEq point hpoint
    have hnonnegative : 0 ≤ patch.coordinates.coordinate point 0 := by
      have hhalf := htarget.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at hhalf
    have hpositive : 0 < patch.coordinates.coordinate point 0 := by
      rw [hcoordinatePoint] at hnonzero
      exact lt_of_le_of_ne hnonnegative (Ne.symm hnonzero)
    have hball : patch.coordinates.coordinate point ∈ ball patch.base patch.radius := hdomain.2.2
    have hcomparison := hmetric (localizedScalar cutoff function)
      (localizedScalar_contMDiff cutoff hcutoff function) (patch.coordinates.coordinate point)
      ⟨ball_subset_closedBall hball, hpositive⟩
    rw [patch.coordinates.parametrization_coordinate point hdomain] at hcomparison
    have hgraph := boundaryGeneratorDensity_eq_on_inner_upper_ball patch cutoff function
      (show patch.coordinates.coordinate point ∈
        ball patch.base patch.radius ∩ upperHalfSpace (0 : SpatialIndex) from ⟨hball, hpositive⟩)
    rw [hcoordinatePoint]
    change data.scalarH1Density (localizedScalar cutoff function) point ≤
      metricBound * boundaryGeneratorDensity patch cutoff function (patch.coordinates.coordinate point)
    rw [hgraph]
    exact hcomparison
  have hzero : ∀ point, point ∉ neighborhood →
      data.scalarH1Density (localizedScalar cutoff function) point = 0 := by
    intro point hpoint
    apply image_eq_zero_of_notMem_tsupport
    intro hsupport
    exact hpoint (hsubordinate (localizedScalar_tsupport cutoff function
      (data.scalarH1Density_support (localizedScalar cutoff function) hsupport)))
  have hmapIntegral : (∫ point in neighborhood, density (coordinate point) ∂data.volume) ≤
      measureBound.toReal * ∫ point, density point := by
    calc
      _ = ∫ point, density point ∂Measure.map coordinate (data.volume.restrict neighborhood) :=
        (integral_map hcoordinate.aemeasurable hmapped.aestronglyMeasurable).symm
      _ ≤ ∫ point, density point ∂measureBound • volume :=
        integral_mono_measure hdomination
          (Eventually.of_forall (boundaryGeneratorDensity_nonneg patch cutoff function)) hscaled
      _ = _ := by rw [integral_smul_measure]; rfl
  calc
    _ = ∫ point in neighborhood,
        data.scalarH1Density (localizedScalar cutoff function) point ∂data.volume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ point in neighborhood, metricBound * density (coordinate point) ∂data.volume :=
      integral_mono_ae (hintrinsic.restrict (s := neighborhood))
        (hpullback.const_mul metricBound) hpointwise
    _ = metricBound * ∫ point in neighborhood, density (coordinate point) ∂data.volume :=
      integral_const_mul _ _
    _ ≤ metricBound * (measureBound.toReal * ∫ point, density point) :=
      mul_le_mul_of_nonneg_left hmapIntegral hmetricNonnegative
    _ = _ := by
      change metricBound * (measureBound.toReal *
        ∫ point, boundaryGeneratorDensity patch cutoff function point) = _
      rw [← boundaryGeneratorGraph_norm_sq_eq_density_integral patch cutoff hcutoff function]
      ring

theorem exists_local_boundary_generator_energy_equivalence
    (patch : BoundaryScalarPatch data) :
    ∃ smaller : BoundaryScalarPatch data,
      smaller.center = patch.center ∧ smaller.change = patch.change ∧
        smaller.coordinates.coordinate = patch.coordinates.coordinate ∧
        smaller.coordinates.parametrization = patch.coordinates.parametrization ∧
        ∃ neighborhood : Set M, IsOpen neighborhood ∧ smaller.center.val ∈ neighborhood ∧
          neighborhood ⊆ smaller.coordinates.domain ∧
          ∀ (cutoff : M → ℝ) (hcutoff : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ cutoff),
            HasCompactSupport cutoff → tsupport cutoff ⊆ neighborhood →
              ∃ forward reverse : ℝ, 0 ≤ forward ∧ 0 ≤ reverse ∧
                ∀ (domain : Set M), IsCompact (closure domain) →
                  ∀ function : smoothGenerators domain,
                    ‖boundaryGeneratorGraph smaller cutoff hcutoff function‖ ^ 2 ≤
                        forward * data.scalarH1Energy (function : M → ℝ) ∧
                      data.scalarH1Energy (localizedScalar cutoff function) ≤
                        reverse * ‖boundaryGeneratorGraph smaller cutoff hcutoff function‖ ^ 2 := by
  obtain ⟨smaller, hcenter, hchange, hcoordinate, hparametrization, hforward⟩ :=
    exists_smaller_boundary_generator_graph_bound_by_global_energy patch
  obtain ⟨neighborhood, hopen, hmem, hsubset, _forwardMeasure, reverseMeasure,
    _hforwardMeasure, hreverseMeasure, coordinate, _parametrization,
    hcoordinateMeasurable, _hparametrizationMeasurable, hcoordinateEq, _hparametrizationEq,
    hcoordinateMap, _hparametrizationMap⟩ := smaller.exists_local_measure_dominations
  have hdomination : Measure.map coordinate (data.volume.restrict neighborhood) ≤
      reverseMeasure • (volume : Measure SpatialPoint) := hcoordinateMap.trans (by
    gcongr
    exact Measure.restrict_le_self)
  obtain ⟨reverseBound, hreverseBound, hreverse⟩ :=
    smaller.exists_intrinsic_localized_energy_bound_of_coordinate_measure_bound neighborhood
      hopen hsubset coordinate hcoordinateMeasurable hcoordinateEq reverseMeasure hreverseMeasure hdomination
  refine ⟨smaller, hcenter, hchange, hcoordinate, hparametrization,
    neighborhood, hopen, hmem, hsubset, ?_⟩
  intro cutoff hcutoff hcompact hsubordinate
  obtain ⟨forwardBound, hforwardBound, hforwardEstimate⟩ := hforward cutoff hcutoff hcompact
  refine ⟨forwardBound, reverseBound, hforwardBound, hreverseBound, ?_⟩
  intro domain hdomain function
  exact ⟨hforwardEstimate domain hdomain function,
    hreverse cutoff hcutoff hcompact hsubordinate domain function⟩

end Integral

end

end JSPPenrose.BoundaryScalarPatch
