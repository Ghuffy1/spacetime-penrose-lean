module

public import JSPPenrose.BoundaryDrift
public import JSPPenrose.CoordinateDerivativeLimit
public import JSPPenrose.ScalarWeakForm

/-!
The density-weighted scalar flux in an ordinary boundary chart. At the
boundary its normal component is a positive multiple of the intrinsic
inward normal derivative. Local C2 regularity gives local C1 regularity
of the flux within the model half-space.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Matrix Set
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

def laplacianFluxVectorWithin (metric : TensorField) (region : Set SpatialPoint)
    (function : SpatialPoint → ℝ) : SpatialPoint → CartesianPoint :=
  fun point i => ∑ j, weightedInverseMetric metric point i j *
    partialDerivativeWithin region j function point

theorem contDiffWithinAt_tensor_det {metric : TensorField} {region : Set SpatialPoint}
    {point : SpatialPoint} (hmetric : ∀ i j,
      ContDiffWithinAt ℝ ∞ (fun other => metric other i j) region point) :
    ContDiffWithinAt ℝ ∞ (fun other => (metric other).det) region point := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffWithinAt.sum fun permutation _ =>
    contDiffWithinAt_const.mul (contDiffWithinAt_prod fun i _ => hmetric (permutation i) i)

theorem contDiffWithinAt_tensor_adjugate_entry {metric : TensorField}
    {region : Set SpatialPoint} {point : SpatialPoint}
    (hmetric : ∀ i j, ContDiffWithinAt ℝ ∞ (fun other => metric other i j) region point)
    (i j : SpatialIndex) :
    ContDiffWithinAt ℝ ∞ (fun other => (metric other).adjugate i j) region point := by
  simp only [Matrix.adjugate_apply]
  apply contDiffWithinAt_tensor_det
    (metric := fun other => (metric other).updateRow j (Pi.single i (1 : ℝ)))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffWithinAt_const
  · simpa only [Matrix.updateRow_ne ha] using hmetric a b

theorem contDiffWithinAt_tensor_inverse {metric : TensorField}
    {region : Set SpatialPoint} {point : SpatialPoint}
    (hmetric : ContDiffWithinAt ℝ ∞ metric region point)
    (hdet : (metric point).det ≠ 0) :
    ContDiffWithinAt ℝ ∞ (fun other => (metric other)⁻¹) region point := by
  have hentry (i j : SpatialIndex) :
      ContDiffWithinAt ℝ ∞ (fun other => metric other i j) region point :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp_contDiffWithinAt point hmetric
  apply contDiffWithinAt_pi.mpr
  intro i
  apply contDiffWithinAt_pi.mpr
  intro j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((contDiffWithinAt_tensor_det hentry).inv hdet).mul
    (contDiffWithinAt_tensor_adjugate_entry hentry i j)

theorem weightedInverseMetric_contDiffWithinAt {metric : TensorField}
    {region : Set SpatialPoint} {point : SpatialPoint}
    (hmetric : ContDiffWithinAt ℝ ∞ metric region point)
    (hdet : 0 < (metric point).det) :
    ContDiffWithinAt ℝ ∞ (weightedInverseMetric metric) region point := by
  have hentry (i j : SpatialIndex) :
      ContDiffWithinAt ℝ ∞ (fun other => metric other i j) region point :=
    (tensorEntryMap i j).contDiff.contDiffAt.comp_contDiffWithinAt point hmetric
  exact ((contDiffWithinAt_tensor_det hentry).sqrt hdet.ne').smul
    (contDiffWithinAt_tensor_inverse hmetric hdet.ne')

theorem laplacianFluxVectorWithin_contDiffWithinAt_one {metric : TensorField}
    {function : SpatialPoint → ℝ} {region : Set SpatialPoint} {point : SpatialPoint}
    (hmetric : ContDiffWithinAt ℝ ∞ metric region point)
    (hfunction : ContDiffWithinAt ℝ 2 function region point)
    (hunique : UniqueDiffOn ℝ region) (hpoint : point ∈ region)
    (hdet : 0 < (metric point).det) :
    ContDiffWithinAt ℝ 1 (laplacianFluxVectorWithin metric region function) region point := by
  have hweighted := (weightedInverseMetric_contDiffWithinAt hmetric hdet).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)
  apply contDiffWithinAt_pi.mpr
  intro i
  apply ContDiffWithinAt.sum
  intro j _
  exact ((tensorEntryMap i j).contDiff.contDiffAt.comp_contDiffWithinAt point hweighted).mul
    ((hfunction.fderivWithin_right hunique (m := 1) (by norm_num) hpoint).clm_apply
      contDiffWithinAt_const)

theorem laplacianFluxVectorWithin_eq {metric : TensorField} {region : Set SpatialPoint}
    {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hregion : region ∈ 𝓝 point) :
    laplacianFluxVectorWithin metric region function point =
      laplacianFluxVector metric function point := by
  funext i
  simp only [laplacianFluxVectorWithin, laplacianFluxVector,
    partialDerivativeWithin_eq hregion]

namespace BoundaryPoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def scalarFlux (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) : SpatialPoint → CartesianPoint :=
  laplacianFluxVectorWithin (metricInBoundaryCoordinates center data)
    (range (𝓡∂ 3)) (function ∘ (extChartAt (𝓡∂ 3) center.val).symm)

theorem gradient_coordinates (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) (i : SpatialIndex) :
    vectorInBoundaryCoordinates center (data.gradient function) point i =
      ∑ j, (metricInBoundaryCoordinates center data point)⁻¹ i j *
        scalarDerivativeWithin center function point (spatialDirection j) := by
  let metric := metricInBoundaryCoordinates center data point
  let vector := vectorInBoundaryCoordinates center (data.gradient function) point
  let components : CartesianPoint := fun j =>
    scalarDerivativeWithin center function point (spatialDirection j)
  have hcomponents : components = metric *ᵥ (fun j => vector j) := by
    funext j
    calc
      components j = data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point)
          (data.gradient function ((extChartAt (𝓡∂ 3) center.val).symm point))
          (inverseDifferentialWithin center point (spatialDirection j)) :=
        (data.gradient_pairing function _ _).symm
      _ = data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point)
          (inverseDifferentialWithin center point vector)
          (inverseDifferentialWithin center point (spatialDirection j)) := by
        rw [inverseWithin_vectorInBoundaryCoordinates center (data.gradient function) hpoint]
      _ = ⟪vector, Elliptic.matrixCLM metric (spatialDirection j)⟫ :=
        metric_pairing_inverseWithin center data point vector (spatialDirection j)
      _ = (metric *ᵥ (fun k => vector k)) j := by
        rw [Matrix.inner_toEuclideanCLM]
        change (fun k => vector k) ⬝ᵥ (metric *ᵥ Pi.single j 1) = _
        rw [Matrix.mulVec_single_one]
        simp only [Matrix.mulVec, dotProduct]
        apply Finset.sum_congr rfl
        intro k _
        change vector k * metric k j = metric j k * vector k
        rw [show metric k j = metric j k from data.metric.symm _ _ _]
        ring
  have hdet : IsUnit metric.det := isUnit_iff_ne_zero.mpr
    ((metricInBoundaryCoordinates_posDef center data hpoint).det_pos.ne')
  have hinverse := congrArg (fun v : CartesianPoint => metric⁻¹ *ᵥ v) hcomponents
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinverse
  exact (congrFun hinverse i).symm

theorem heightGradient_norm_sq (center : BoundaryPoint M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    data.tangentNorm ((extChartAt (𝓡∂ 3) center.val).symm point)
        (data.gradient (height center) ((extChartAt (𝓡∂ 3) center.val).symm point)) ^ 2 =
      (metricInBoundaryCoordinates center data point)⁻¹ 0 0 := by
  let actual := (extChartAt (𝓡∂ 3) center.val).symm point
  have hsource : actual ∈ (chartAt (EuclideanHalfSpace 3) center.val).source := by
    simpa only [actual, extChartAt_source] using
      (extChartAt (𝓡∂ 3) center.val).map_target hpoint
  have hheight (j : SpatialIndex) :
      scalarDerivativeWithin center (height center) point (spatialDirection j) =
        spatialDirection j 0 := by
    change mvfderiv (I := 𝓡∂ 3) (height center) actual
      (inverseDifferentialWithin center point (spatialDirection j)) = _
    rw [height_derivative center hsource]
    exact congrArg (fun vector : SpatialPoint => vector 0)
      (congrArg (fun derivative => derivative (spatialDirection j))
        (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm hpoint))
  calc
    _ = data.metric.inner actual (data.gradient (height center) actual)
        (data.gradient (height center) actual) := data.tangentNorm_sq _ _
    _ = mvfderiv (I := 𝓡∂ 3) (height center) actual
        (data.gradient (height center) actual) := data.gradient_pairing _ _ _
    _ = vectorInBoundaryCoordinates center (data.gradient (height center)) point 0 :=
      height_derivative center hsource _
    _ = ∑ j, (metricInBoundaryCoordinates center data point)⁻¹ 0 j * spatialDirection j 0 := by
      rw [gradient_coordinates center data (height center) hpoint]
      simp only [hheight]
    _ = _ := by simp [spatialDirection]

theorem heightGradient_norm_eq_sqrt_inverseEntry (center : BoundaryPoint M)
    (data : SmoothInitialData M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    data.tangentNorm ((extChartAt (𝓡∂ 3) center.val).symm point)
        (data.gradient (height center) ((extChartAt (𝓡∂ 3) center.val).symm point)) =
      Real.sqrt ((metricInBoundaryCoordinates center data point)⁻¹ 0 0) := by
  rw [← heightGradient_norm_sq center data hpoint, Real.sqrt_sq (data.tangentNorm_nonneg _ _)]

theorem height_derivative_gradient_eq_normal (center point : BoundaryPoint M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    mvfderiv (I := 𝓡∂ 3) (height center) point.val (data.gradient function point.val) =
      data.tangentNorm point.val (data.gradient (height center) point.val) *
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) := by
  have hpositive := data.gradient_norm_pos (height_regular center hpoint)
  rw [data.boundaryUnitNormal_eq_extension center point hpoint,
    SmoothInitialData.boundaryNormalExtension, SmoothInitialData.unitGradient,
    map_smul, smul_eq_mul]
  calc
    _ = data.metric.inner point.val (data.gradient (height center) point.val)
        (data.gradient function point.val) := (data.gradient_pairing _ _ _).symm
    _ = data.metric.inner point.val (data.gradient function point.val)
        (data.gradient (height center) point.val) := data.metric.symm _ _ _
    _ = mvfderiv (I := 𝓡∂ 3) function point.val (data.gradient (height center) point.val) :=
      data.gradient_pairing _ _ _
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hpositive.ne', one_mul]

def scalarFluxNormalFactor (center : BoundaryPoint M) (data : SmoothInitialData M)
    (point : BoundaryPoint M) : ℝ :=
  Real.sqrt ((metricInBoundaryCoordinates center data
    ((extChartAt (𝓡∂ 3) center.val) point.val)).det) *
    data.tangentNorm point.val (data.gradient (height center) point.val)

theorem scalarFluxNormalFactor_pos (center : BoundaryPoint M) (data : SmoothInitialData M)
    (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    0 < scalarFluxNormalFactor center data point := by
  have hsource : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hpoint
  exact mul_pos
    (Real.sqrt_pos.mpr
      ((metricInBoundaryCoordinates_posDef center data
        ((extChartAt (𝓡∂ 3) center.val).map_source hsource)).det_pos))
    (data.gradient_norm_pos (height_regular center hpoint))

theorem scalarFluxNormalFactor_eq (center : BoundaryPoint M) (data : SmoothInitialData M)
    (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source) :
    scalarFluxNormalFactor center data point =
      Real.sqrt ((metricInBoundaryCoordinates center data
        ((extChartAt (𝓡∂ 3) center.val) point.val)).det) *
      Real.sqrt ((metricInBoundaryCoordinates center data
        ((extChartAt (𝓡∂ 3) center.val) point.val))⁻¹ 0 0) := by
  have hsource : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hpoint
  have hnorm := heightGradient_norm_eq_sqrt_inverseEntry center data
    ((extChartAt (𝓡∂ 3) center.val).map_source hsource)
  rw [(extChartAt (𝓡∂ 3) center.val).left_inv hsource] at hnorm
  exact congrArg
    (fun norm => Real.sqrt ((metricInBoundaryCoordinates center data
      ((extChartAt (𝓡∂ 3) center.val) point.val)).det) * norm) hnorm

theorem scalarFlux_normal (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val) :
    scalarFlux center data function ((extChartAt (𝓡∂ 3) center.val) point.val) 0 =
      scalarFluxNormalFactor center data point *
        mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) := by
  let coordinate := (extChartAt (𝓡∂ 3) center.val) point.val
  have hsource : point.val ∈ (extChartAt (𝓡∂ 3) center.val).source := by
    simpa only [extChartAt_source] using hpoint
  have htarget := (extChartAt (𝓡∂ 3) center.val).map_source hsource
  have hinverse : (extChartAt (𝓡∂ 3) center.val).symm coordinate = point.val :=
    (extChartAt (𝓡∂ 3) center.val).left_inv hsource
  have hfunction' : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function
      ((extChartAt (𝓡∂ 3) center.val).symm coordinate) := by
    rwa [hinverse]
  have hderivative := scalarDerivativeWithin_eq_fderivWithin center function htarget hfunction'
    (Subset.rfl : range (𝓡∂ 3) ⊆ range (𝓡∂ 3))
    ((𝓡∂ 3).uniqueDiffOn coordinate (extChartAt_target_subset_range center.val htarget))
  have hgradient := gradient_coordinates center data function htarget 0
  have hcoordinate : vectorInBoundaryCoordinates center (data.gradient function) coordinate 0 =
      mvfderiv (I := 𝓡∂ 3) (height center) point.val (data.gradient function point.val) := by
    rw [height_derivative center hpoint]
    change (show SpatialPoint from mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint)
      (extChartAt (𝓡∂ 3) center.val)
      ((extChartAt (𝓡∂ 3) center.val).symm coordinate)
      (data.gradient function ((extChartAt (𝓡∂ 3) center.val).symm coordinate))) 0 = _
    rw [hinverse]
  calc
    _ = Real.sqrt ((metricInBoundaryCoordinates center data coordinate).det) *
        (∑ j, (metricInBoundaryCoordinates center data coordinate)⁻¹ 0 j *
          scalarDerivativeWithin center function coordinate (spatialDirection j)) := by
      dsimp only [coordinate]
      simp only [scalarFlux, laplacianFluxVectorWithin, weightedInverseMetric,
        partialDerivativeWithin, ← hderivative, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, mul_assoc]
    _ = Real.sqrt ((metricInBoundaryCoordinates center data coordinate).det) *
        vectorInBoundaryCoordinates center (data.gradient function) coordinate 0 := by
      rw [← hgradient]
    _ = _ := by
      rw [hcoordinate, height_derivative_gradient_eq_normal center point data function hpoint]
      exact (mul_assoc _ _ _).symm

theorem scalarFlux_normal_eq_zero_iff (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val) :
    scalarFlux center data function ((extChartAt (𝓡∂ 3) center.val) point.val) 0 = 0 ↔
      mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) = 0 := by
  rw [scalarFlux_normal center data function point hpoint hfunction,
    mul_eq_zero, or_iff_right (scalarFluxNormalFactor_pos center data point hpoint).ne']

theorem scalarFlux_subtract_lift_normal_eq_zero (center : BoundaryPoint M)
    (data : SmoothInitialData M) (function lift : M → ℝ) (point : BoundaryPoint M)
    (hpoint : point.val ∈ (chartAt (EuclideanHalfSpace 3) center.val).source)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point.val)
    (hlift : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) lift point.val)
    (hneumann : mvfderiv (I := 𝓡∂ 3) function point.val (data.boundaryUnitNormal.value point) =
      mvfderiv (I := 𝓡∂ 3) lift point.val (data.boundaryUnitNormal.value point)) :
    scalarFlux center data (fun other => function other - lift other)
      ((extChartAt (𝓡∂ 3) center.val) point.val) 0 = 0 := by
  apply (scalarFlux_normal_eq_zero_iff center data _ point hpoint (hfunction.sub hlift)).mpr
  let normal : SpatialTangent point.val := data.boundaryUnitNormal.value point
  change mvfderiv (I := 𝓡∂ 3) (fun other => function other - lift other) point.val normal = 0
  have hderivative := mvfderiv_fun_sub hfunction hlift
  have hvalue := congrArg (fun derivative : SpatialTangent point.val →L[ℝ] ℝ => derivative normal)
    hderivative
  change mvfderiv (I := 𝓡∂ 3) (fun other => function other - lift other) point.val normal =
    mvfderiv (I := 𝓡∂ 3) function point.val normal -
      mvfderiv (I := 𝓡∂ 3) lift point.val normal at hvalue
  exact hvalue.trans (sub_eq_zero.mpr hneumann)

theorem scalarFlux_contDiffWithinAt_one (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    ContDiffWithinAt ℝ 1 (scalarFlux center data function) (range (𝓡∂ 3)) point := by
  have hmetric : ContDiffWithinAt ℝ ∞ (metricInBoundaryCoordinates center data)
      (range (𝓡∂ 3)) point :=
    (metricInBoundaryCoordinates_contDiffOn center data point hpoint).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin_of_mem hpoint)
  have hscalar : ContDiffWithinAt ℝ 2
      (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) (range (𝓡∂ 3)) point := by
    rw [← contMDiffWithinAt_iff_contDiffWithinAt]
    exact hfunction.comp_contMDiffWithinAt point
      (contMDiffWithinAt_extChartAt_symm_range center.val hpoint)
  exact laplacianFluxVectorWithin_contDiffWithinAt_one hmetric hscalar
    (𝓡∂ 3).uniqueDiffOn (extChartAt_target_subset_range center.val hpoint)
    ((metricInBoundaryCoordinates_posDef center data hpoint).det_pos)

theorem scalarFlux_eq_interior (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (interiorSmoothCoordinateChart center.val).chart.target) :
    scalarFlux center data function point =
      laplacianFluxVector ((interiorSmoothCoordinateChart center.val).metricInCoordinates data)
        (function ∘ (interiorSmoothCoordinateChart center.val).chart.symm) point := by
  have hinverse : ((interiorSmoothCoordinateChart center.val).chart.symm : SpatialPoint → M) =
      (extChartAt (𝓡∂ 3) center.val).symm :=
    interiorEuclideanChart_symm_coe center.val
  rw [hinverse]
  have hregion : range (𝓡∂ 3) ∈ 𝓝 point := by
    apply mem_of_superset
      ((interiorSmoothCoordinateChart center.val).chart.open_target.mem_nhds hpoint)
    intro other hother
    apply extChartAt_target_subset_range center.val
    apply interior_subset
    simpa only [interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hother
  rw [scalarFlux, laplacianFluxVectorWithin_eq hregion]
  funext i
  simp only [laplacianFluxVector, weightedInverseMetric,
    metricInBoundaryCoordinates_eq_interior center data hpoint]

theorem spatialDivergence_scalarFlux (center : BoundaryPoint M) (data : SmoothInitialData M)
    (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) (hpositive : 0 < point 0)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function
      ((extChartAt (𝓡∂ 3) center.val).symm point)) :
    spatialDivergence (scalarFlux center data function) point =
      Real.sqrt ((metricInBoundaryCoordinates center data point).det) *
        data.laplacian function ((extChartAt (𝓡∂ 3) center.val).symm point) := by
  let coordinateChart := interiorSmoothCoordinateChart center.val
  have hpointInterior : point ∈ coordinateChart.chart.target := by
    apply mem_interior_target center hpoint
    simpa only [interior_range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq] using hpositive
  have hflux : scalarFlux center data function =ᶠ[𝓝 point]
      laplacianFluxVector (coordinateChart.metricInCoordinates data)
        (function ∘ coordinateChart.chart.symm) := by
    filter_upwards [coordinateChart.chart.open_target.mem_nhds hpointInterior] with other hother
    exact scalarFlux_eq_interior center data function hother
  have hdivergence : spatialDivergence (scalarFlux center data function) point =
      spatialDivergence (laplacianFluxVector (coordinateChart.metricInCoordinates data)
        (function ∘ coordinateChart.chart.symm)) point := by
    unfold spatialDivergence
    rw [hflux.fderiv_eq]
  rw [hdivergence, spatialDivergence_laplacianFlux_two
    (coordinateChart.metricInCoordinates_contDiffAt data hpointInterior)
    (coordinateChart.scalar_contDiffAt_of_contMDiffAt_two function hpointInterior hfunction)
    ((coordinateChart.metricInCoordinates_posDef data hpointInterior).det_pos)
    (coordinateChart.metricInCoordinates_symmetric data)]
  rw [← coordinateChart.laplacian_eq_coordinates_of_contMDiffAt_two data function
    hpointInterior hfunction, metricInBoundaryCoordinates_eq_interior center data hpointInterior]
  have hinverse : (coordinateChart.chart.symm : SpatialPoint → M) =
      (extChartAt (𝓡∂ 3) center.val).symm :=
    interiorEuclideanChart_symm_coe center.val
  rw [hinverse]

theorem inverse_coordinate_mem_boundary (center : BoundaryPoint M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) (hzero : point 0 = 0) :
    (extChartAt (𝓡∂ 3) center.val).symm point ∈ (𝓡∂ 3).boundary M := by
  have hsource : (extChartAt (𝓡∂ 3) center.val).symm point ∈
      (chartAt (EuclideanHalfSpace 3) center.val).source := by
    simpa only [extChartAt_source] using (extChartAt (𝓡∂ 3) center.val).map_target hpoint
  apply (height_eq_zero_iff center hsource).mp
  change (extChartAt (𝓡∂ 3) center.val)
    ((extChartAt (𝓡∂ 3) center.val).symm point) 0 = 0
  rw [(extChartAt (𝓡∂ 3) center.val).right_inv hpoint]
  exact hzero

end BoundaryPoint

end

end JSPPenrose
