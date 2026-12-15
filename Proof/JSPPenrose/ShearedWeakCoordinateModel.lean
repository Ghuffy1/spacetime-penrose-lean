module

public import JSPPenrose.HalfSpaceC1WeakLimit
public import JSPPenrose.ReflectedWeakCoordinateModel
public import JSPPenrose.ShearedScalarCoefficientData

/-!
The actual sheared boundary chart gives the coordinate model used by the
weak maximum principle. Its coefficients, measurable extensions, weak
gradient, integrability, and coordinate inverse identity are constructed
from compact one-sided C1 data and the upper-half weak residual.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

open EllipticPdes.Sobolev EllipticPdes.Regularity
open NeumannReflection WeakComparison

theorem integrableOn_of_compact_continuous_representative
    {compact region : Set SpatialPoint} (hcompact : IsCompact compact)
    (hregion : MeasurableSet region) (hsubset : region ⊆ compact)
    {function representative : SpatialPoint → ℝ}
    (hcontinuous : ContinuousOn representative compact)
    (hequal : EqOn function representative region) : IntegrableOn function region volume := by
  exact ((hcontinuous.integrableOn_compact hcompact).mono_set hsubset).congr_fun
    (fun point hpoint => (hequal hpoint).symm) hregion

theorem memLp_two_of_compact_continuous_representative
    {compact region : Set SpatialPoint} (hcompact : IsCompact compact)
    (hregion : MeasurableSet region) (hsubset : region ⊆ compact)
    {function representative : SpatialPoint → ℝ}
    (hcontinuous : ContinuousOn representative compact)
    (hequal : EqOn function representative region) : MemLp function 2 (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hcontinuous
  have hmeasurable : AEStronglyMeasurable function (volume.restrict region) :=
    ((hcontinuous.mono hsubset).aestronglyMeasurable hregion).congr
      ((ae_restrict_mem hregion).mono fun point hpoint => (hequal hpoint).symm)
  apply MemLp.of_bound hmeasurable bound
  filter_upwards [ae_restrict_mem hregion] with point hpoint
  rw [hequal hpoint]
  exact hbound point (hsubset hpoint)

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem shearScalar_contDiffWithinAt_one
    (center : BoundaryPoint M) (coefficient : SpatialPoint → SpatialPoint)
    (hnormal : ∀ point, coefficient point 0 = 0) (function : M → ℝ) {point : SpatialPoint}
    (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (htarget : BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function
      (shearParametrization center coefficient point)) :
    ContDiffWithinAt ℝ 1 (function ∘ shearParametrization center coefficient) (range (𝓡∂ 3)) point := by
  have hinverse : ContMDiffWithinAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1
      (extChartAt (𝓡∂ 3) center.val).symm (range (𝓡∂ 3))
      (BoundaryShear.shearMap 0 coefficient point) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := 1) center.val _ htarget).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem htarget)
  have houter : ContDiffWithinAt ℝ 1 (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)
      (range (𝓡∂ 3)) (BoundaryShear.shearMap 0 coefficient point) := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    have hfunction' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function
        ((extChartAt (𝓡∂ 3) center.val).symm (BoundaryShear.shearMap 0 coefficient point)) := hfunction
    exact hfunction'.comp_contMDiffWithinAt (BoundaryShear.shearMap 0 coefficient point) hinverse
  exact houter.comp point
    ((BoundaryShear.shearMap_contDiffAt 0 hcoefficient).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffWithinAt
    (shearMap_preserves_halfSpace coefficient hnormal)

theorem sheared_coordinate_continuous_and_left_inverse
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hbaseSource : (extChartAt (𝓡∂ 3) center.val) center.val ∈ change.source) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    let coordinate := fun point : M => change.symm ((extChartAt (𝓡∂ 3) center.val) point)
    ContinuousAt coordinate center.val ∧
      coordinate center.val = (extChartAt (𝓡∂ 3) center.val) center.val ∧
      ∀ᶠ point in 𝓝 center.val,
        0 ≤ coordinate point 0 ∧ shearParametrization center coefficient (coordinate point) = point := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let base := (extChartAt (𝓡∂ 3) center.val) center.val
  have hbase : base 0 = 0 :=
    height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hfixed : change base = base := by
    rw [hformula]
    exact BoundaryShear.shearMap_fix_interface 0 coefficient base hbase
  have hbaseTarget : base ∈ change.target := by
    rw [← hfixed]
    exact change.map_source hbaseSource
  have hcontinuous : ContinuousAt
      (fun point : M => change.symm ((extChartAt (𝓡∂ 3) center.val) point)) center.val :=
    (change.continuousAt_symm hbaseTarget).comp (continuousAt_extChartAt center.val)
  refine ⟨hcontinuous, ?_, ?_⟩
  · change change.symm base = base
    have hleft : change.symm (change base) = base := change.left_inv hbaseSource
    simpa only [hfixed] using hleft
  · filter_upwards [extChartAt_source_mem_nhds (I := 𝓡∂ 3) center.val,
      (continuousAt_extChartAt (I := 𝓡∂ 3) center.val).preimage_mem_nhds
        (change.open_target.mem_nhds hbaseTarget)] with point hpoint htarget
    have hright : change (change.symm ((extChartAt (𝓡∂ 3) center.val) point)) =
        (extChartAt (𝓡∂ 3) center.val) point := change.right_inv htarget
    have hheight := extChartAt_target_subset_range center.val
      ((extChartAt (𝓡∂ 3) center.val).map_source hpoint)
    rw [range_modelWithCornersEuclideanHalfSpace] at hheight
    constructor
    · have hnormal := congrArg (fun value : SpatialPoint => value 0) hright
      rw [hformula, BoundaryShear.shearMap_normal 0 coefficient
        (BoundaryShear.boundaryCoefficient_normal 0 _)] at hnormal
      exact hnormal.symm ▸ hheight
    · change (extChartAt (𝓡∂ 3) center.val).symm
        (BoundaryShear.shearMap 0 coefficient (change.symm ((extChartAt (𝓡∂ 3) center.val) point))) = point
      rw [← hformula, hright, (extChartAt (𝓡∂ 3) center.val).left_inv hpoint]

theorem sheared_scalar_normal_zero_on_closedHalfBall
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (base : SpatialPoint) (hbase : base 0 = 0) {radius : ℝ} (hradius : 0 < radius)
    (hpatch : closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆ change.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function)
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0) :
    let coefficient := BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
    ∀ point ∈ closedBall base radius, point 0 = 0 →
      fderivWithin ℝ (function ∘ shearParametrization center coefficient)
        (closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) point
          (EuclideanSpace.single 0 1) = 0 := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let compact := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hupper : compact ⊆ range (𝓡∂ 3) := by
    intro point hpoint
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hbaseRange : base ∈ range (𝓡∂ 3) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hbase.ge
  have hunique : UniqueDiffOn ℝ compact := by
    simpa only [compact, closedUpperHalfSpace, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  dsimp only
  intro point hpoint hzero
  have hcompactPoint : point ∈ compact := ⟨hpoint, hzero.ge⟩
  have htarget : BoundaryShear.shearMap 0 coefficient point ∈
      (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    exact hmaps ⟨hpatch hcompactPoint, hupper hcompactPoint⟩
  have htargetPoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rwa [BoundaryShear.shearMap_fix_interface 0 coefficient point hzero] at htarget
  let boundary : BoundaryPoint M :=
    ⟨(extChartAt (𝓡∂ 3) center.val).symm point, inverse_coordinate_mem_boundary center htargetPoint hzero⟩
  have hsource : boundary.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 3) center.val).map_target htargetPoint
  have hright : (extChartAt (𝓡∂ 3) center.val) boundary.val = point :=
    (extChartAt (𝓡∂ 3) center.val).right_inv htargetPoint
  have hnormal := shearedScalar_normalDerivative_eq_zero_of_neumann center data function boundary
    hsource (hfunction.mdifferentiableAt one_ne_zero) (hneumann boundary)
  rw [hright] at hnormal
  have hregular : ContDiffAt ℝ ∞ coefficient point :=
    (hshear point (hpatch hcompactPoint)).contDiffAt (change.open_source.mem_nhds (hpatch hcompactPoint))
  have hwithin := shearScalar_hasFDerivWithinAt center coefficient
    (BoundaryShear.boundaryCoefficient_normal 0 _) function (hregular.differentiableAt (by simp)) htarget
    (hfunction.mdifferentiableAt one_ne_zero)
  rw [fderivWithin_subset hupper (hunique point hcompactPoint) hwithin.differentiableWithinAt]
  exact hnormal

theorem exists_sheared_local_weak_coordinate_model
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (radius : ℝ) (hradius : 0 < radius)
    (hpatch : closedBall ((extChartAt (𝓡∂ 3) center.val) center.val) radius ∩
      closedUpperHalfSpace (0 : SpatialIndex) ⊆ change.source)
    (function drift : M → ℝ)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function) (hdrift : Continuous drift)
    (hneumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0)
    (hresidual :
      let coefficient := BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
      let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
      let parametrization := shearParametrization center coefficient
      let scalar := function ∘ parametrization
      let source := fun point => Real.sqrt (metric point).det * drift (parametrization point) *
        Real.sqrt (⟪coordinatePrincipal metric point (gradient scalar point), gradient scalar point⟫)
      ∀ test : SpatialPoint → ℝ, ContDiff ℝ (⊤ : ℕ∞) test → HasCompactSupport test →
        tsupport test ⊆ ball ((extChartAt (𝓡∂ 3) center.val) center.val) radius →
        (∫ point in upperHalfSpace (0 : SpatialIndex), coordinateWeakResidual
          (fun point row column => weightedInverseMetric metric point column row)
          (fun direction => partialD direction scalar) source test point) = 0) :
    ∃ model : LocalWeakCoordinateModel function center.val, model.source = 0 := by
  classical
  let base := (extChartAt (𝓡∂ 3) center.val) center.val
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let metric := BoundaryShear.pulledBackMetric 0 coefficient (metricInBoundaryCoordinates center data)
  let parametrization := shearParametrization center coefficient
  let coordinate := fun point : M => change.symm ((extChartAt (𝓡∂ 3) center.val) point)
  let scalar := function ∘ parametrization
  let compact := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let upper := ball base radius ∩ upperHalfSpace (0 : SpatialIndex)
  let weight := fun point => Real.sqrt (metric point).det * drift (parametrization point)
  let principal := coordinatePrincipal metric
  let projection := upperHalfBallProjection (0 : SpatialIndex) base radius hradius.le
  let globalPrincipal := principal ∘ projection
  let globalWeight := weight ∘ projection
  have hbase : base 0 = 0 :=
    height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
  have hbaseCompact : base ∈ compact := ⟨mem_closedBall_self hradius.le, hbase.ge⟩
  have hupperSubset : upper ⊆ compact := by
    intro point hpoint
    exact ⟨ball_subset_closedBall hpoint.1, (show 0 < point 0 from hpoint.2).le⟩
  have hupperMeasurable : MeasurableSet upper := isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace 0)
  have hhalf : compact ⊆ range (𝓡∂ 3) := by
    intro point hpoint
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hregular (point : SpatialPoint) (hpoint : point ∈ compact) : ContDiffAt ℝ ∞ coefficient point :=
    (hshear point (hpatch hpoint)).contDiffAt (change.open_source.mem_nhds (hpatch hpoint))
  have htarget (point : SpatialPoint) (hpoint : point ∈ compact) :
      BoundaryShear.shearMap 0 coefficient point ∈ (extChartAt (𝓡∂ 3) center.val).target := by
    rw [← hformula]
    exact hmaps ⟨hpatch hpoint, hhalf hpoint⟩
  have hscalar : ContDiffOn ℝ 1 scalar compact := fun point hpoint =>
    (shearScalar_contDiffWithinAt_one center coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
      function (hregular point hpoint) (htarget point hpoint) (hfunction.contMDiffAt (x := parametrization point))).mono hhalf
  have hmetric : ContinuousOn metric compact := fun point hpoint =>
    (pulledBackBoundaryMetric_contDiffWithinAt center data coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint)
      (htarget point hpoint)).continuousWithinAt.mono hhalf
  have hpositive (point : SpatialPoint) (hpoint : point ∈ compact) : (metric point).PosDef :=
    pulledBackBoundaryMetric_posDef center data coefficient (htarget point hpoint)
      (BoundaryShear.shearDerivative_injective_of_chart coefficient change hformula hforward hinverse
        (hpatch hpoint) ((hregular point hpoint).differentiableAt (by simp)))
  have hinverseMetric := tensorInverse_continuousOn hmetric
    (fun point hpoint => (hpositive point hpoint).det_pos.ne')
  have hprincipal : ContinuousOn principal compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn hinverseMetric
  have hparametrization : ContinuousOn parametrization compact := fun point hpoint =>
    (shearParametrization_continuousWithinAt center coefficient
      (BoundaryShear.boundaryCoefficient_normal 0 _) (hregular point hpoint)
      (htarget point hpoint)).mono hhalf
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) compact :=
    (((continuous_id : Continuous (fun value : CovariantTensor => value)).matrix_det).comp_continuousOn hmetric).sqrt
  have hweight : ContinuousOn weight compact := hdensity.mul (hdrift.comp_continuousOn hparametrization)
  have hprojection (point : SpatialPoint) : projection point ∈ compact :=
    upperHalfBallProjection_mem 0 base hbase radius hradius.le point
  have hprojectionFix (point : SpatialPoint) (hpoint : point ∈ compact) : projection point = point :=
    upperHalfBallProjection_eq_self 0 base radius hradius.le hpoint
  have hprojectionContinuous : Continuous projection :=
    (upperHalfBallProjection_lipschitzWith 0 base radius hradius.le).continuous
  have hglobalPrincipal : Continuous globalPrincipal :=
    hprincipal.comp_continuous hprojectionContinuous hprojection
  have hglobalWeight : Continuous globalWeight :=
    hweight.comp_continuous hprojectionContinuous hprojection
  have hprincipalEqual (point : SpatialPoint) (hpoint : point ∈ compact) :
      globalPrincipal point = principal point := by
    change principal (projection point) = principal point
    rw [hprojectionFix point hpoint]
  have hweightEqual (point : SpatialPoint) (hpoint : point ∈ compact) : globalWeight point = weight point := by
    change weight (projection point) = weight point
    rw [hprojectionFix point hpoint]
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    principal compact hcompact ⟨base, hbaseCompact⟩ hprincipal
    (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
    (fun point hpoint vector hvector => coordinatePrincipal_positive (hpositive point hpoint) vector hvector)
  obtain ⟨principalBound, hprincipalBound⟩ := hcompact.exists_bound_of_continuousOn hprincipal
  obtain ⟨weightBound, hweightBound⟩ := hcompact.exists_bound_of_continuousOn hweight
  obtain ⟨extension, operator, ⟨hoperator⟩, hoperatorPrincipal, htransport, hpotential,
      hextension, hlocal, _⟩ := exists_sheared_reflected_operator_and_boundary_coefficients center data
    change hformula hforward hinverse hshear hmaps base hbase radius hradius.le hpatch
  have hoperatorLocal (point : SpatialPoint) (hpoint : point ∈ ball base radius) (row column : SpatialIndex) :
      operator.a point row column = reflectedMatrix 0
        (fun point row column => weightedInverseMetric metric point column row) point row column := by
    exact congrFun (congrFun (hlocal point hpoint) row) column
  have hunique : UniqueDiffOn ℝ compact := by
    have hbaseRange : base ∈ range (𝓡∂ 3) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hbase.ge
    simpa only [compact, closedUpperHalfSpace, range_modelWithCornersEuclideanHalfSpace] using
      uniqueDiffOn_closedBall_inter_halfSpace hbaseRange hradius
  let derivative := fun index point => fderivWithin ℝ scalar compact point (spatialDirection index)
  have hderivativeContinuous (index : SpatialIndex) : ContinuousOn (derivative index) compact :=
    (hscalar.continuousOn_fderivWithin hunique le_rfl).clm_apply continuousOn_const
  have hneighborhood (point : SpatialPoint) (hpoint : point ∈ upper) : compact ∈ 𝓝 point := by
    have hopen : IsOpen upper := isOpen_ball.inter
      (isOpen_lt (f := fun _ : SpatialPoint => (0 : ℝ))
        (g := fun other : SpatialPoint => other (0 : SpatialIndex)) continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : SpatialIndex)).continuous)
    exact Filter.mem_of_superset (hopen.mem_nhds hpoint) hupperSubset
  have hderivativeEqual (point : SpatialPoint) (hpoint : point ∈ upper) (index : SpatialIndex) :
      derivative index point = partialD index scalar point := by
    dsimp only [derivative, partialD]
    rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint)]
    rfl
  have hvalueUpper : MemLp scalar 2 (volume.restrict upper) :=
    memLp_two_of_compact_continuous_representative hcompact hupperMeasurable hupperSubset
      hscalar.continuousOn (fun _ _ => rfl)
  have hgradientUpper (index : SpatialIndex) : MemLp (partialD index scalar) 2 (volume.restrict upper) :=
    memLp_two_of_compact_continuous_representative hcompact hupperMeasurable hupperSubset
      (hderivativeContinuous index) (fun point hpoint => (hderivativeEqual point hpoint index).symm)
  have hvalueL2 : MemLp (evenExtension 0 scalar) 2 (volume.restrict (ball base radius)) :=
    memLp_signedExtension_on_ball 0 1 radius base hbase hvalueUpper
  have hgradientL2 (index : SpatialIndex) : MemLp
      (gradientExtension 0 (fun direction => partialD direction scalar) index) 2
      (volume.restrict (ball base radius)) :=
    memLp_signedExtension_on_ball 0 (reflectionSign 0 index) radius base hbase (hgradientUpper index)
  have hflux (column : SpatialIndex) : IntegrableOn
      (fun point => ∑ row, weightedInverseMetric metric point column row * partialD row scalar point) upper volume := by
    apply integrableOn_of_compact_continuous_representative hcompact hupperMeasurable hupperSubset
      (representative := fun point => ∑ row, weightedInverseMetric metric point column row * derivative row point)
    · apply continuousOn_finsetSum
      intro row _
      have hentry : ContinuousOn (fun point => (metric point)⁻¹ column row) compact := by
        change ContinuousOn ((tensorEntryMap column row) ∘ (fun point => (metric point)⁻¹)) compact
        exact (tensorEntryMap column row).continuous.comp_continuousOn hinverseMetric
      change ContinuousOn (fun point => Real.sqrt (metric point).det *
        (metric point)⁻¹ column row * derivative row point) compact
      exact (hdensity.mul hentry).mul (hderivativeContinuous row)
    · intro point hpoint
      simp only [hderivativeEqual point hpoint]
  have hgradientVector (point : SpatialPoint) :
      (WithLp.toLp 2 (fun index => partialD index scalar point) : SpatialPoint) = gradient scalar point := by
    ext index
    simpa only [PiLp.toLp_apply, partialD_eq_partialDerivative] using
      (gradient_coordinate_apply scalar point index).symm
  let withinGradient := gradientWithin scalar compact
  have hwithinContinuous : ContinuousOn withinGradient compact :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hscalar.continuousOn_fderivWithin hunique le_rfl)
  have hsource : IntegrableOn
      (fun point => globalWeight point * Real.sqrt
        (⟪globalPrincipal point (WithLp.toLp 2 (fun index => partialD index scalar point)),
          WithLp.toLp 2 (fun index => partialD index scalar point)⟫)) upper volume := by
    apply integrableOn_of_compact_continuous_representative hcompact hupperMeasurable hupperSubset
      (representative := fun point => weight point * Real.sqrt
        (⟪principal point (withinGradient point), withinGradient point⟫))
    · exact hweight.mul (((hprincipal.clm_apply hwithinContinuous).inner hwithinContinuous).sqrt)
    · intro point hpoint
      change globalWeight point * Real.sqrt
        (⟪globalPrincipal point (WithLp.toLp 2 (fun index => partialD index scalar point)),
          WithLp.toLp 2 (fun index => partialD index scalar point)⟫) =
        weight point * Real.sqrt (⟪principal point (withinGradient point), withinGradient point⟫)
      rw [hprincipalEqual point (hupperSubset hpoint), hweightEqual point (hupperSubset hpoint), hgradientVector]
      have hwithin : withinGradient point = gradient scalar point := by
        dsimp only [withinGradient, gradientWithin, gradient]
        rw [fderivWithin_of_mem_nhds (hneighborhood point hpoint)]
      rw [hwithin]
  have hresidualGlobal (test : SpatialPoint → ℝ) (htest : ContDiff ℝ (⊤ : ℕ∞) test)
      (hsupport : HasCompactSupport test) (hsupportBall : tsupport test ⊆ ball base radius) :
      (∫ point in upperHalfSpace (0 : SpatialIndex),
        (∑ column, (∑ row, weightedInverseMetric metric point column row * partialD row scalar point) *
          partialD column test point) - globalWeight point * Real.sqrt
            (⟪globalPrincipal point (WithLp.toLp 2 (fun index => partialD index scalar point)),
              WithLp.toLp 2 (fun index => partialD index scalar point)⟫) * test point) = 0 := by
    let localSource := fun point => weight point * Real.sqrt
      (⟪principal point (gradient scalar point), gradient scalar point⟫)
    have h : (∫ point in upperHalfSpace (0 : SpatialIndex),
        coordinateWeakResidual (fun point row column => weightedInverseMetric metric point column row)
          (fun direction => partialD direction scalar) localSource test point) = 0 :=
      hresidual test htest hsupport hsupportBall
    refine (integral_congr_ae ?_).trans h
    filter_upwards [ae_restrict_mem (measurableSet_upperHalfSpace (0 : SpatialIndex))] with point hpoint
    by_cases hball : point ∈ ball base radius
    · simp only [coordinateWeakResidual, localSource,
        hprincipalEqual point (hupperSubset ⟨hball, hpoint⟩),
        hweightEqual point (hupperSubset ⟨hball, hpoint⟩), hgradientVector]
    · have hnotSupport : point ∉ tsupport test := fun h => hball (hsupportBall h)
      have htestZero : test point = 0 := image_eq_zero_of_notMem_tsupport hnotSupport
      have hpartialZero (direction : SpatialIndex) : partialD direction test point = 0 :=
        image_eq_zero_of_notMem_tsupport
          (fun h => hnotSupport (tsupport_partialD_subset direction test h))
      simp only [coordinateWeakResidual, htestZero, hpartialZero, mul_zero,
        Finset.sum_const_zero, sub_self]
  obtain ⟨hcoordinate, hcoordinateBase, hleftInverse⟩ :=
    sheared_coordinate_continuous_and_left_inverse center data change hformula (hpatch hbaseCompact)
  have hnormal := sheared_scalar_normal_zero_on_closedHalfBall center data change hformula hshear hmaps
    base hbase hradius hpatch function hfunction hneumann
  apply exists_reflected_metric_local_model function center.val 0 coordinate hcoordinate parametrization
    hleftInverse base hcoordinateBase hbase hradius operator hoperator
    (fun point row column => weightedInverseMetric metric point column row) hoperatorLocal htransport hpotential
    globalPrincipal globalWeight hglobalPrincipal.measurable hglobalWeight.measurable hscalar hnormal
    ellipticity (max 0 principalBound) (max 0 weightBound) hellipticity (le_max_left _ _) (le_max_left _ _)
  · intro point hpoint hnonnegative
    rw [hprincipalEqual point ⟨ball_subset_closedBall hpoint, hnonnegative⟩]
    exact (hprincipalBound point ⟨ball_subset_closedBall hpoint, hnonnegative⟩).trans (le_max_right _ _)
  · intro point hpoint hnonnegative
    rw [hweightEqual point ⟨ball_subset_closedBall hpoint, hnonnegative⟩]
    have hbound : |weight point| ≤ weightBound := by
      simpa only [Real.norm_eq_abs] using
        hweightBound point ⟨ball_subset_closedBall hpoint, hnonnegative⟩
    exact hbound.trans (le_max_right _ _)
  · intro point hpoint hnonnegative
    rw [hprincipalEqual point ⟨ball_subset_closedBall hpoint, hnonnegative⟩]
    exact helliptic.coercive point ⟨ball_subset_closedBall hpoint, hnonnegative⟩ _
  · exact hvalueL2
  · exact hgradientL2
  · exact hflux
  · exact hsource
  · exact hresidualGlobal

theorem exists_sheared_local_weak_coordinate_model_of_C1_limit
    (center : BoundaryPoint M) (data : SmoothInitialData M)
    (change : OpenPartialHomeomorph SpatialPoint SpatialPoint)
    (hformula : (change : SpatialPoint → SpatialPoint) = BoundaryShear.shearMap 0
      (BoundaryShear.boundaryCoefficient 0
        (fun point => (metricInBoundaryCoordinates center data point)⁻¹)))
    (hforward : ContDiffOn ℝ ∞ change change.source) (hinverse : ContDiffOn ℝ ∞ change.symm change.target)
    (hshear : ContDiffOn ℝ ∞ (BoundaryShear.boundaryCoefficient 0
      (fun point => (metricInBoundaryCoordinates center data point)⁻¹)) change.source)
    (hmaps : MapsTo change (change.source ∩ range (𝓡∂ 3))
      (extChartAt (𝓡∂ 3) center.val).target)
    (radius : ℝ) (hradius : 0 < radius)
    (hpatch : closedBall ((extChartAt (𝓡∂ 3) center.val) center.val) radius ∩
      closedUpperHalfSpace (0 : SpatialIndex) ⊆ change.source)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (drift regularizer forcing lift : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (hlift : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ lift)
    (scales : ℕ → ℝ) (hscales : Tendsto scales atTop (𝓝 0))
    (hsequence : ∀ᶠ index in atTop, ∀ point ∈
      closedBall ((extChartAt (𝓡∂ 3) center.val) center.val) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index)
        (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ
        (sequence index ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (closedBall ((extChartAt (𝓡∂ 3) center.val) center.val) radius ∩ closedUpperHalfSpace (0 : SpatialIndex)))
      (fderivWithin ℝ
        (limit ∘ shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)))
        (closedBall ((extChartAt (𝓡∂ 3) center.val) center.val) radius ∩ closedUpperHalfSpace (0 : SpatialIndex)))
      atTop (closedBall ((extChartAt (𝓡∂ 3) center.val) center.val) radius ∩ closedUpperHalfSpace (0 : SpatialIndex)))
    (hequation : ∀ᶠ index in atTop, ∀ point ∈
      ball ((extChartAt (𝓡∂ 3) center.val) center.val) radius, 0 < point 0 →
      -data.laplacian (sequence index) (shearParametrization center (BoundaryShear.boundaryCoefficient 0
        (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) =
        data.regularizedLaplacianSource (fun other => sequence index other + scales index * lift other)
          drift (fun other => scales index * regularizer other) (fun other => scales index * forcing other)
          (shearParametrization center (BoundaryShear.boundaryCoefficient 0
            (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point) +
        scales index * data.laplacian lift (shearParametrization center (BoundaryShear.boundaryCoefficient 0
          (fun other => (metricInBoundaryCoordinates center data other)⁻¹)) point))
    (hneumann : ∀ᶠ index in atTop, ∀ point : BoundaryPoint M,
      point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source →
      (extChartAt (𝓡∂ 3) center.val) point.val ∈ ball ((extChartAt (𝓡∂ 3) center.val) center.val) radius →
        mvfderiv (I := 𝓡∂ 3) (sequence index) point.val (data.boundaryUnitNormal.value point) = 0)
    (hlimitNeumann : ∀ point : BoundaryPoint M,
      mvfderiv (I := 𝓡∂ 3) limit point.val (data.boundaryUnitNormal.value point) = 0) :
    ∃ model : LocalWeakCoordinateModel limit center.val, model.source = 0 := by
  let coefficient := BoundaryShear.boundaryCoefficient 0
    (fun point => (metricInBoundaryCoordinates center data point)⁻¹)
  let base := (extChartAt (𝓡∂ 3) center.val) center.val
  let compact := closedBall base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)
  have hbase : base 0 = 0 :=
    height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)
  have hhalf : compact ⊆ range (𝓡∂ 3) := by
    intro point hpoint
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact hpoint.2
  have hscalar : ContDiffOn ℝ 1 (limit ∘ shearParametrization center coefficient) compact := by
    intro point hpoint
    have hregular : ContDiffAt ℝ ∞ coefficient point :=
      (hshear point (hpatch hpoint)).contDiffAt (change.open_source.mem_nhds (hpatch hpoint))
    have htarget : BoundaryShear.shearMap 0 coefficient point ∈
        (extChartAt (𝓡∂ 3) center.val).target := by
      rw [← hformula]
      exact hmaps ⟨hpatch hpoint, hhalf hpoint⟩
    exact (shearScalar_contDiffWithinAt_one center coefficient (BoundaryShear.boundaryCoefficient_normal 0 _)
      limit hregular htarget (hlimit.contMDiffAt (x := shearParametrization center coefficient point))).mono hhalf
  have hresidual := lifted_sheared_halfSpace_residual_of_C1_limit center data change hformula hforward hinverse
    hshear hmaps base hbase hradius hpatch sequence limit drift regularizer forcing lift
    hdrift hregularizer hforcing hlift scales hscales hsequence hscalar hderivatives hequation hneumann
  apply exists_sheared_local_weak_coordinate_model center data change hformula hforward hinverse hshear hmaps
    radius hradius hpatch limit drift hlimit hdrift hlimitNeumann
  dsimp only
  intro test htest hsupport hsupportBall
  exact (hresidual test htest hsupport hsupportBall).2

end BoundaryPoint

end

end JSPPenrose
