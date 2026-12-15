module

public import JSPPenrose.BoundaryShearMetric
public import JSPPenrose.BoundaryDrift
public import JSPPenrose.CoordinateDerivativeLimit

/-!
The actual manifold parametrization obtained by composing a boundary-chart
inverse with a smooth normal-coordinate-preserving shear. Its derivative
and pulled-back metric are identified with the explicit shear formulas.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.BoundaryPoint

open Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def shearParametrization (center : BoundaryPoint M) (coefficient : SpatialPoint → SpatialPoint) :
    SpatialPoint → M :=
  (extChartAt (𝓡∂ 3) center.val).symm ∘ BoundaryShear.shearMap 0 coefficient

theorem shearMap_preserves_halfSpace (coefficient : SpatialPoint → SpatialPoint)
    (hnormal : ∀ point, coefficient point 0 = 0) :
    MapsTo (BoundaryShear.shearMap 0 coefficient) (range (𝓡∂ 3)) (range (𝓡∂ 3)) := by
  intro point hpoint
  rw [range_modelWithCornersEuclideanHalfSpace] at hpoint ⊢
  change 0 ≤ BoundaryShear.shearMap 0 coefficient point 0
  rw [BoundaryShear.shearMap_normal 0 coefficient hnormal]
  exact hpoint

theorem shearParametrization_mfderivWithin (center : BoundaryPoint M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    {point : SpatialPoint} (hpoint : point ∈ range (𝓡∂ 3))
    (hcoefficient : DifferentiableAt ℝ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target) :
    mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (shearParametrization center coefficient)
        (range (𝓡∂ 3)) point =
      (inverseDifferentialWithin center (BoundaryShear.shearMap 0 coefficient point)).comp
        (BoundaryShear.shearDerivative 0 coefficient point) := by
  have houter := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓡∂ 3) htarget).hasMFDerivWithinAt
  have hinner : HasMFDerivWithinAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint)
      (BoundaryShear.shearMap 0 coefficient) (range (𝓡∂ 3)) point
      (BoundaryShear.shearDerivative 0 coefficient point) :=
    (BoundaryShear.shearMap_hasFDerivAt 0 hcoefficient).hasMFDerivAt.hasMFDerivWithinAt
  have hcomposition := houter.comp point hinner (shearMap_preserves_halfSpace coefficient hnormal)
  exact hcomposition.mfderivWithin ((𝓡∂ 3).uniqueMDiffOn point hpoint)

def shearParametrizedMetric (center : BoundaryPoint M) (data : SmoothInitialData M)
    (coefficient : SpatialPoint → SpatialPoint) : TensorField :=
  fun point row column => data.metric.inner (shearParametrization center coefficient point)
    (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (shearParametrization center coefficient)
      (range (𝓡∂ 3)) point (spatialDirection row))
    (mfderivWithin 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) (shearParametrization center coefficient)
      (range (𝓡∂ 3)) point (spatialDirection column))

theorem shearParametrizedMetric_eq_pulledBackMetric (center : BoundaryPoint M)
    (data : SmoothInitialData M) (coefficient : SpatialPoint → SpatialPoint)
    (hnormal : ∀ point, coefficient point 0 = 0)
    {point : SpatialPoint} (hpoint : point ∈ range (𝓡∂ 3))
    (hcoefficient : DifferentiableAt ℝ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target) :
    shearParametrizedMetric center data coefficient point =
      BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data) point := by
  ext row column
  unfold shearParametrizedMetric
  rw [shearParametrization_mfderivWithin center coefficient hnormal hpoint hcoefficient htarget]
  change data.metric.inner
    ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryShear.shearMap 0 coefficient point))
    (inverseDifferentialWithin center (BoundaryShear.shearMap 0 coefficient point)
      (BoundaryShear.shearDerivative 0 coefficient point (spatialDirection row)))
    (inverseDifferentialWithin center (BoundaryShear.shearMap 0 coefficient point)
      (BoundaryShear.shearDerivative 0 coefficient point (spatialDirection column))) = _
  rw [metric_pairing_inverseWithin, Matrix.inner_toEuclideanCLM]
  have hbilinear := BoundaryShear.pulledBackMetric_bilinear 0 coefficient
    (metricInBoundaryCoordinates center data) point (spatialDirection row) (spatialDirection column)
  simp only [Matrix.toBilin'_apply'] at hbilinear
  rw [← hbilinear]
  simp [spatialDirection, dotProduct, Matrix.mulVec, PiLp.single_apply]

theorem shearParametrizedMetric_inverse_mixed_zero (center : BoundaryPoint M)
    (data : SmoothInitialData M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) (hzero : point 0 = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
    (∀ row, row ≠ 0 → (shearParametrizedMetric center data coefficient point)⁻¹ row 0 = 0) ∧
    (∀ column, column ≠ 0 → (shearParametrizedMetric center data coefficient point)⁻¹ 0 column = 0) := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun other => (metricInBoundaryCoordinates center data other)⁻¹)
  have hregion : (extChartAt (𝓡∂ 3) center.val).target ∈
      𝓝[{other : SpatialPoint | 0 ≤ other 0}] point := by
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      (extChartAt_target_mem_nhdsWithin_of_mem hpoint)
  have hregular : ContDiffAt ℝ ∞ coefficient point :=
    BoundaryShear.boundaryCoefficient_contDiffAt 0 hzero hregion
      (fun row column => inverseMetricInBoundaryCoordinates_entry_contDiffOn center data row column point hpoint)
      (metricInBoundaryCoordinates_posDef center data hpoint).inv.diag_pos
  have hmaps : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target := by
    rwa [BoundaryShear.shearMap_fix_interface 0 coefficient point hzero]
  have hequal := shearParametrizedMetric_eq_pulledBackMetric center data coefficient
    (BoundaryShear.boundaryCoefficient_normal 0 _) (extChartAt_target_subset_range center.val hpoint)
    (hregular.differentiableAt (by simp)) hmaps
  change (∀ row, row ≠ 0 → (shearParametrizedMetric center data coefficient point)⁻¹ row 0 = 0) ∧ _
  rw [hequal]
  exact BoundaryShear.actual_pulledBackMetric_inverse_mixed_zero 0
    (metricInBoundaryCoordinates center data) hzero (metricInBoundaryCoordinates_posDef center data hpoint)

theorem shearScalar_hasFDerivWithinAt (center : BoundaryPoint M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    (function : M → ℝ) {point : SpatialPoint}
    (hcoefficient : DifferentiableAt ℝ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      (shearParametrization center coefficient point)) :
    HasFDerivWithinAt (function ∘ shearParametrization center coefficient)
      ((scalarDerivativeWithin center function (BoundaryShear.shearMap 0 coefficient point)).comp
        (BoundaryShear.shearDerivative 0 coefficient point)) (range (𝓡∂ 3)) point := by
  have houter := hasFDerivWithinAt_scalar_of_mdifferentiableAt center function htarget hfunction
  have hinner : HasFDerivWithinAt (BoundaryShear.shearMap 0 coefficient)
      (BoundaryShear.shearDerivative 0 coefficient point) (range (𝓡∂ 3)) point :=
    (BoundaryShear.shearMap_hasFDerivAt 0 hcoefficient).hasFDerivWithinAt
  exact houter.comp point hinner (shearMap_preserves_halfSpace coefficient hnormal)

theorem shearScalar_fderivWithin (center : BoundaryPoint M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    (function : M → ℝ) {point : SpatialPoint} (hpoint : point ∈ range (𝓡∂ 3))
    (hcoefficient : DifferentiableAt ℝ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      (shearParametrization center coefficient point)) :
    fderivWithin ℝ (function ∘ shearParametrization center coefficient) (range (𝓡∂ 3)) point =
      (scalarDerivativeWithin center function (BoundaryShear.shearMap 0 coefficient point)).comp
        (BoundaryShear.shearDerivative 0 coefficient point) :=
  (shearScalar_hasFDerivWithinAt center coefficient hnormal function hcoefficient htarget hfunction).fderivWithin
    ((𝓡∂ 3).uniqueDiffOn point hpoint)

theorem shearScalar_contDiffWithinAt_two (center : BoundaryPoint M)
    (coefficient : SpatialPoint → SpatialPoint) (hnormal : ∀ point, coefficient point 0 = 0)
    (function : M → ℝ) {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
      (shearParametrization center coefficient point)) :
    ContDiffWithinAt ℝ 2 (function ∘ shearParametrization center coefficient)
      (range (𝓡∂ 3)) point := by
  have hinverse : ContMDiffWithinAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 2
      (extChartAt (𝓡∂ 3) center.val).symm (range (𝓡∂ 3))
      (BoundaryShear.shearMap 0 coefficient point) := by
    have hlocal := contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := 2) center.val
      (BoundaryShear.shearMap 0 coefficient point) htarget
    exact hlocal.mono_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem htarget)
  have houter : ContDiffWithinAt ℝ 2
      (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) (range (𝓡∂ 3))
      (BoundaryShear.shearMap 0 coefficient point) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    have hfunction' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
        ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryShear.shearMap 0 coefficient point)) := hfunction
    exact hfunction'.comp_contMDiffWithinAt (BoundaryShear.shearMap 0 coefficient point) hinverse
  have hinner := (BoundaryShear.shearMap_contDiffAt 0 hcoefficient).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  exact houter.comp point hinner.contDiffWithinAt (shearMap_preserves_halfSpace coefficient hnormal)

theorem exists_boundary_shear_chart_in_target
    (center : BoundaryPoint M) (data : SmoothInitialData M) :
    let metric := metricInBoundaryCoordinates center data
    let coefficient := BoundaryShear.boundaryCoefficient 0 (fun other => (metric other)⁻¹)
    let coordinate := (extChartAt (𝓡∂ 3) center.val) center.val
    ∃ chart : OpenPartialHomeomorph SpatialPoint SpatialPoint,
      coordinate ∈ chart.source ∧ coordinate ∈ chart.target ∧
      (chart : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ point ∈ chart.source, chart point 0 = point 0) ∧
      (∀ point ∈ chart.target, chart.symm point 0 = point 0) ∧
      MapsTo chart (chart.source ∩ range (𝓡∂ 3))
        (extChartAt (𝓡∂ 3) center.val).target := by
  let metric := metricInBoundaryCoordinates center data
  let coefficient := BoundaryShear.boundaryCoefficient 0 (fun other => (metric other)⁻¹)
  let coordinate := (extChartAt (𝓡∂ 3) center.val) center.val
  obtain ⟨original, hsource, htarget, hsubset, hformula, hsmooth, hinverseSmooth,
      hnormal, hinverseNormal, hmixed⟩ := exists_smooth_orthogonalizing_boundary_coordinates center data
  have hopenSource := original.open_source.mem_nhds hsource
  have hcontinuous := (original.continuousOn coordinate hsource).continuousAt hopenSource
  have htargetNeighborhood :
      (extChartAt (𝓡∂ 3) center.val).target ∪ (range (𝓡∂ 3))ᶜ ∈ 𝓝 coordinate :=
    extChartAt_target_union_compl_range_mem_nhds_of_mem
      ((extChartAt (𝓡∂ 3) center.val).map_source (mem_extChartAt_source center.val))
  have hfixed : original coordinate = coordinate := by
    rw [hformula]
    apply BoundaryShear.shearMap_fix_interface
    exact height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hpreimage : original ⁻¹' ((extChartAt (𝓡∂ 3) center.val).target ∪ (range (𝓡∂ 3))ᶜ)
      ∈ 𝓝 coordinate := by
    apply hcontinuous
    rwa [hfixed]
  obtain ⟨neighborhood, hneighborhoodSubset, hopen, hcenter⟩ :=
    mem_nhds_iff.mp (inter_mem hopenSource hpreimage)
  let chart := original.restrOpen neighborhood hopen
  have hchartSource : coordinate ∈ chart.source := ⟨hsource, hcenter⟩
  have hchartFormula : (chart : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0 coefficient :=
    hformula
  have hchartTarget : coordinate ∈ chart.target := by
    have h := chart.map_source hchartSource
    change original coordinate ∈ chart.target at h
    rwa [hfixed] at h
  refine ⟨chart, hchartSource, hchartTarget, hchartFormula, hsmooth.mono inter_subset_left,
    ?_, ?_, ?_, ?_⟩
  · exact hinverseSmooth.mono (fun _ hpoint => hpoint.1)
  · exact fun point hpoint => hnormal point hpoint.1
  · exact fun point hpoint => hinverseNormal point hpoint.1
  · intro point hpoint
    have hmap : original point ∈ (extChartAt (𝓡∂ 3) center.val).target ∪ (range (𝓡∂ 3))ᶜ :=
      (hneighborhoodSubset hpoint.1.2).2
    rcases hmap with htarget | hnegative
    · exact htarget
    · exfalso
      apply hnegative
      change chart point ∈ range (𝓡∂ 3)
      rw [range_modelWithCornersEuclideanHalfSpace] at hpoint ⊢
      change 0 ≤ original point 0
      rw [hnormal point hpoint.1.1]
      exact hpoint.2

end JSPPenrose.BoundaryPoint
