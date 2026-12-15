module

public import JSPPenrose.CoupledCompactSource
public import JSPPenrose.CoupledMetricSource
public import JSPPenrose.PositiveMatrixFrame
public import JSPPenrose.CoordinateInitialData
public import EllipticPdes.Sobolev.Graph

/-!
The actual positive square-root metric frame reproduces the coordinate
profile flux and tensor source at the same implicit height.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix
open scoped BigOperators ContDiff RealInnerProductSpace Matrix.Norms.Elementwise


open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem positiveMatrixFrame_selfadjoint (matrix : CovariantTensor) :
    (positiveMatrixFrame matrix).adjoint = positiveMatrixFrame matrix := by
  have hstar : star (CFC.sqrt matrix) = CFC.sqrt matrix := (CFC.sqrt_nonneg matrix).star_eq
  change star ((Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)) =
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)
  rw [← map_star, hstar]

theorem positiveMatrixFrame_square (matrix : CovariantTensor) (hpositive : matrix.PosSemidef) :
    (positiveMatrixFrame matrix).comp (positiveMatrixFrame matrix) = Elliptic.matrixCLM matrix := by
  simpa only [positiveMatrixFrame_selfadjoint matrix] using positiveMatrixFrame_gram matrix hpositive

private theorem frame_entry_symmetric (matrix : CovariantTensor) (row column : SpatialIndex) :
    positiveMatrixFrame matrix (spatialDirection row) column =
      positiveMatrixFrame matrix (spatialDirection column) row := by
  have h := (positiveMatrixFrame matrix).adjoint_inner_right
    (spatialDirection row) (spatialDirection column)
  simpa only [positiveMatrixFrame_selfadjoint, spatialDirection,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, RCLike.conj_to_real] using h.symm

private theorem frame_row_pairing (matrix : CovariantTensor) (hpositive : matrix.PosSemidef)
    (row column : SpatialIndex) :
    (∑ index : SpatialIndex,
      positiveMatrixFrame matrix (spatialDirection index) row *
        positiveMatrixFrame matrix (spatialDirection index) column) = matrix row column := by
  calc
    _ = inner ℝ (positiveMatrixFrame matrix (spatialDirection row))
        (positiveMatrixFrame matrix (spatialDirection column)) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
      apply Finset.sum_congr rfl
      intro index _
      rw [frame_entry_symmetric matrix index row, frame_entry_symmetric matrix index column]
    _ = inner ℝ (spatialDirection row)
        ((positiveMatrixFrame matrix).adjoint (positiveMatrixFrame matrix (spatialDirection column))) :=
      ((positiveMatrixFrame matrix).adjoint_inner_right _ _).symm
    _ = matrix row column := by
      change inner ℝ (spatialDirection row)
        (((positiveMatrixFrame matrix).adjoint.comp (positiveMatrixFrame matrix))
          (spatialDirection column)) = _
      rw [positiveMatrixFrame_gram matrix hpositive]
      simp only [spatialDirection, EuclideanSpace.inner_single_left, map_one, one_mul,
        Elliptic.matrixCLM_apply, EuclideanSpace.single, PiLp.single_apply,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem frameTensor_matrixForm_trace (matrix tensor : CovariantTensor)
    (hpositive : matrix.PosSemidef) :
    MetricContraction.trace
      (frameTensor (CoordinateInitialData.matrixForm tensor) (positiveMatrixFrame matrix)) =
        ∑ row : SpatialIndex, ∑ column : SpatialIndex, matrix row column * tensor row column := by
  rw [MetricContraction.trace_eq_sum _ (EuclideanSpace.basisFun SpatialIndex ℝ)]
  simp only [frameTensor_apply, EuclideanSpace.basisFun_apply, 
    CoordinateInitialData.matrixForm_apply]
  calc
    _ = ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        tensor row column * ∑ index : SpatialIndex,
          positiveMatrixFrame matrix (spatialDirection index) row *
            positiveMatrixFrame matrix (spatialDirection index) column := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro row _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro column _
      apply Finset.sum_congr rfl
      intro index _
      simp only [spatialDirection] <;> ring
    _ = _ := by
      simp_rw [frame_row_pairing matrix hpositive]
      apply Finset.sum_congr rfl
      intro row _
      apply Finset.sum_congr rfl
      intro column _
      ring

theorem frame_coordinate_norm_sq (base : TensorField) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) :
    ‖positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)‖ ^ 2 =
      WarpedGraph.gradientPairing base scalar scalar point := by
  rw [positiveMatrixFrame_norm_sq _ hpositive.inv.posSemidef]
  simp only [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec,
    gradient_coordinate_apply, WarpedGraph.gradientPairing, coordinateGradient]

theorem frame_coordinate_height (base : TensorField) (height prescribed scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (scale : ℝ) (hscale : 0 < scale)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point) :
    profileHeight scale hscale
      (prescribed point, positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)) = height point := by
  symm
  apply profileHeight_unique scale hscale
  rw [frame_coordinate_norm_sq base scalar hpositive]
  exact hequation

private theorem frame_coordinate_weight (base : TensorField) (height scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) (lapse : ℝ → ℝ) :
    fluxWeight lapse (height point) (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)) =
      coordinateFluxWeight base lapse height scalar point := by
  simp only [fluxWeight, heightDenominator, frame_coordinate_norm_sq base scalar hpositive,
    coordinateFluxWeight, normSquareFluxWeight]

private theorem frame_coordinate_response (base : TensorField) (height scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef) (lapse : ℝ → ℝ) :
    heightResponse lapse (height point) (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)) =
      normSquareResponse lapse (height point) (WarpedGraph.gradientPairing base scalar scalar point) := by
  simp only [heightResponse, heightFraction, heightDenominator,
    frame_coordinate_norm_sq base scalar hpositive, normSquareResponse]

theorem frame_coordinate_tensorTrace (base tensor : TensorField)
    (height scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (lapse : ℝ → ℝ) :
    coupledTensorTrace lapse (height point)
      (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point))
      (frameTensor (CoordinateInitialData.matrixForm (tensor point)) (positiveMatrixFrame ((base point)⁻¹))) =
        coordinateTensorTrace base tensor lapse height scalar point := by
  have hframe : positiveMatrixFrame ((base point)⁻¹)
      (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)) =
        WithLp.toLp 2 (coordinateGradient base scalar point) := by
    have h := congrArg (fun operator : SpatialPoint →L[ℝ] SpatialPoint => operator (gradient scalar point))
      (positiveMatrixFrame_square _ hpositive.inv.posSemidef)
    rw [ContinuousLinearMap.comp_apply] at h
    rw [h]
    ext row
    simp only [Elliptic.matrixCLM_apply, gradient_coordinate_apply, PiLp.toLp_apply, coordinateGradient]
  have hquadratic : frameTensor (CoordinateInitialData.matrixForm (tensor point))
      (positiveMatrixFrame ((base point)⁻¹))
      (normalizedSlope lapse (height point) (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)))
      (normalizedSlope lapse (height point) (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point))) =
        coordinateFluxWeight base lapse height scalar point ^ 2 *
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            tensor point row column * coordinateGradient base scalar point row *
              coordinateGradient base scalar point column) := by
    simp only [frameTensor_apply, normalizedSlope, map_smul, hframe,
      frame_coordinate_weight base height scalar hpositive lapse,
      CoordinateInitialData.matrixForm_apply, PiLp.smul_apply, PiLp.toLp_apply, smul_eq_mul]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, frameTensor_apply, CoordinateInitialData.matrixForm_apply, hframe, PiLp.toLp_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    ring
  rw [coupledTensorTrace, frameTensor_matrixForm_trace _ _ hpositive.inv.posSemidef, hquadratic,
    frame_coordinate_response base height scalar hpositive lapse]
  simp only [coordinateTensorTrace, coordinateCoupledPrincipal, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  ring

theorem frame_coordinate_flux (base : TensorField) (density height prescribed scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpositive : (base point).PosDef)
    (scale : ℝ) (hscale : 0 < scale)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point) :
    metricProfileFlux scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
      density prescribed point (gradient scalar point) =
        density point • WithLp.toLp 2 (coordinateScalarFlux base (profileLapse scale) height scalar point) := by
  rw [metricProfileFlux_gram, positiveMatrixFrame_gram _ hpositive.inv.posSemidef,
    frame_coordinate_height base height prescribed scalar hpositive scale hscale hequation,
    frame_coordinate_weight base height scalar hpositive (profileLapse scale)]
  ext row
  simp only [PiLp.smul_apply, coordinateScalarFlux, Pi.smul_apply, Elliptic.matrixCLM_apply,
    gradient_coordinate_apply, coordinateGradient, PiLp.toLp_apply, smul_eq_mul]
  ring

theorem frame_coordinate_source (base tensor : TensorField)
    (density height prescribed scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (scale : ℝ) (hscale : 0 < scale)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point) :
    metricProfileSource scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
      density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
      (gradient prescribed) point (gradient scalar point) =
        density point * (coordinateTensorTrace base tensor (profileLapse scale) height scalar point -
          coordinateFluxWeight base (profileLapse scale) height scalar point *
            logarithmicSlope (profileLapse scale) (height point) *
              coordinateAxialCoefficient base (profileLapse scale) height scalar point *
                WarpedGraph.gradientPairing base prescribed scalar point) := by
  have hinner : inner ℝ (positiveMatrixFrame ((base point)⁻¹) (gradient prescribed point))
      (positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)) =
        WarpedGraph.gradientPairing base prescribed scalar point := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (gradient prescribed point)
      (((positiveMatrixFrame ((base point)⁻¹)).adjoint.comp (positiveMatrixFrame ((base point)⁻¹)))
        (gradient scalar point)) = _
    rw [positiveMatrixFrame_gram _ hpositive.inv.posSemidef]
    simp only [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM, dotProduct, Matrix.mulVec,
      gradient_coordinate_apply, WarpedGraph.gradientPairing, coordinateGradient]
  unfold metricProfileSource profileTensorSource
  dsimp only
  rw [frame_coordinate_height base height prescribed scalar hpositive scale hscale hequation,
    frame_coordinate_tensorTrace base tensor height scalar hpositive (profileLapse scale),
    frame_coordinate_weight base height scalar hpositive (profileLapse scale), hinner]
  simp only [axialCoefficient, frame_coordinate_response base height scalar hpositive (profileLapse scale),
    heightDenominator, frame_coordinate_norm_sq base scalar hpositive,
    coordinateAxialCoefficient]

theorem frame_coordinate_source_div (base tensor : TensorField)
    (density height prescribed scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base point).PosDef) (scale : ℝ) (hscale : 0 < scale)
    (hdensity : density point ≠ 0)
    (hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar point) (height point) = prescribed point) :
    metricProfileSource scale hscale (fun other => positiveMatrixFrame ((base other)⁻¹))
      density prescribed (fun other => CoordinateInitialData.matrixForm (tensor other))
      (gradient prescribed) point (gradient scalar point) / density point =
        coordinateTensorTrace base tensor (profileLapse scale) height scalar point -
          coordinateFluxWeight base (profileLapse scale) height scalar point *
            logarithmicSlope (profileLapse scale) (height point) *
              coordinateAxialCoefficient base (profileLapse scale) height scalar point *
                WarpedGraph.gradientPairing base prescribed scalar point := by
  rw [frame_coordinate_source base tensor density height prescribed scalar hpositive scale hscale hequation]
  field_simp [hdensity]

private theorem gradient_inner_affine (vector : SpatialPoint) (offset : ℝ) (point : SpatialPoint) :
    gradient (fun other => inner ℝ vector other + offset) point = vector := by
  have hderivative : fderiv ℝ (fun other => inner ℝ vector other + offset) point = innerSL ℝ vector := by
    simpa only [innerSL_apply_apply] using
      ((innerSL ℝ vector).hasFDerivAt.add_const offset).fderiv
  apply ext_inner_left ℝ
  intro direction
  rw [EllipticPdes.inner_gradient_right, hderivative, innerSL_apply_apply, real_inner_comm]

def rawCoordinateHeight (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (prescribed : ℝ) (covector : SpatialPoint) : ℝ :=
  profileHeight scale hscale
    (prescribed, Real.sqrt (inner ℝ covector (Elliptic.matrixCLM matrix covector)))

def rawCoordinateFluxWeight (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (prescribed : ℝ) (covector : SpatialPoint) : ℝ :=
  normSquareFluxWeight (profileLapse scale) (rawCoordinateHeight scale hscale matrix prescribed covector)
    (inner ℝ covector (Elliptic.matrixCLM matrix covector))

def rawCoordinatePrincipal (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (prescribed : ℝ) (covector : SpatialPoint) : CovariantTensor :=
  let height := rawCoordinateHeight scale hscale matrix prescribed covector
  let normSq := inner ℝ covector (Elliptic.matrixCLM matrix covector)
  matrix - (((logarithmicSlope (profileLapse scale) height + 4) /
    normSquareResponse (profileLapse scale) height normSq) *
      rawCoordinateFluxWeight scale hscale matrix prescribed covector ^ 2) •
        Matrix.vecMulVec (WithLp.ofLp (Elliptic.matrixCLM matrix covector))
          (WithLp.ofLp (Elliptic.matrixCLM matrix covector))

def rawCoordinateSource (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : CovariantTensor) (prescribed : ℝ)
    (prescribedGradient covector : SpatialPoint) : ℝ :=
  let height := rawCoordinateHeight scale hscale matrix prescribed covector
  let normSq := inner ℝ covector (Elliptic.matrixCLM matrix covector)
  (∑ row : SpatialIndex, ∑ column : SpatialIndex,
    rawCoordinatePrincipal scale hscale matrix prescribed covector row column * tensor row column) -
      rawCoordinateFluxWeight scale hscale matrix prescribed covector *
        logarithmicSlope (profileLapse scale) height * normSquareAxialCoefficient (profileLapse scale) height normSq *
          inner ℝ prescribedGradient (Elliptic.matrixCLM matrix covector)

theorem frame_raw_height (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (scale : ℝ) (hscale : 0 < scale) (prescribed : ℝ) (covector : SpatialPoint) :
    profileHeight scale hscale (prescribed, positiveMatrixFrame matrix covector) =
      rawCoordinateHeight scale hscale matrix prescribed covector := by
  apply profileHeight_unique scale hscale
    (prescribed, Real.sqrt (inner ℝ covector (Elliptic.matrixCLM matrix covector)))
  have hnorm : 0 ≤ inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    rw [← positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]
    positivity
  have h := profileHeight_equation scale hscale (prescribed, positiveMatrixFrame matrix covector)
  rw [positiveMatrixFrame_norm_sq matrix hpositive.posSemidef] at h
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnorm] using h

theorem frame_raw_flux (scale : ℝ) (hscale : 0 < scale)
    (matrix : CovariantTensor) (hpositive : matrix.PosDef)
    (density prescribed : ℝ) (covector : SpatialPoint) :
    metricProfileFlux scale hscale (fun _ : Unit => positiveMatrixFrame matrix)
      (fun _ => density) (fun _ => prescribed) () covector =
        (density * rawCoordinateFluxWeight scale hscale matrix prescribed covector) •
          Elliptic.matrixCLM matrix covector := by
  rw [metricProfileFlux_gram, positiveMatrixFrame_gram matrix hpositive.posSemidef,
    frame_raw_height matrix hpositive scale hscale prescribed covector]
  simp only [rawCoordinateFluxWeight, fluxWeight, heightDenominator,
    normSquareFluxWeight, positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]

theorem frame_raw_source (scale : ℝ) (hscale : 0 < scale)
    (matrix tensor : CovariantTensor) (hpositive : matrix.PosDef)
    (density prescribed : ℝ) (prescribedGradient covector : SpatialPoint) :
    metricProfileSource scale hscale (fun _ : Unit => positiveMatrixFrame matrix)
      (fun _ => density) (fun _ => prescribed) (fun _ => CoordinateInitialData.matrixForm tensor)
      (fun _ => prescribedGradient) () covector =
        density * rawCoordinateSource scale hscale matrix tensor prescribed prescribedGradient covector := by
  let base : TensorField := fun _ => matrix⁻¹
  let tensorField : TensorField := fun _ => tensor
  let scalar : SpatialPoint → ℝ := fun other => inner ℝ covector other + 0
  let value : SpatialPoint → ℝ := fun other => inner ℝ prescribedGradient other + prescribed
  let height : SpatialPoint → ℝ := fun _ => rawCoordinateHeight scale hscale matrix prescribed covector
  have hinverse : (matrix⁻¹)⁻¹ = matrix :=
    Matrix.nonsing_inv_nonsing_inv matrix (isUnit_iff_ne_zero.mpr hpositive.det_pos.ne')
  have hbase : (base 0).PosDef := hpositive.inv
  have hgradient : ∀ point, gradient scalar point = covector :=
    fun point => gradient_inner_affine covector 0 point
  have hvalueGradient : ∀ point, gradient value point = prescribedGradient :=
    fun point => gradient_inner_affine prescribedGradient prescribed point
  have hnorm : WarpedGraph.gradientPairing base scalar scalar 0 =
      inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
    calc
      _ = ‖positiveMatrixFrame ((base 0)⁻¹) (gradient scalar 0)‖ ^ 2 :=
        (frame_coordinate_norm_sq base scalar hbase).symm
      _ = _ := by
        rw [show (base 0)⁻¹ = matrix by exact hinverse, hgradient]
        exact positiveMatrixFrame_norm_sq matrix hpositive.posSemidef covector
  have hequation : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing base scalar scalar 0) (height 0) = value 0 := by
    rw [hnorm]
    have h := profileHeight_equation scale hscale
      (prescribed, Real.sqrt (inner ℝ covector (Elliptic.matrixCLM matrix covector)))
    have hnonnegative : 0 ≤ inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
      rw [← positiveMatrixFrame_norm_sq matrix hpositive.posSemidef]
      positivity
    simpa only [height, rawCoordinateHeight, value, inner_zero_right, zero_add,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnonnegative] using h
  have h := frame_coordinate_source base tensorField (fun _ => density) height value scalar
    hbase scale hscale hequation
  have hpairing : WarpedGraph.gradientPairing base value scalar 0 =
      inner ℝ prescribedGradient (Elliptic.matrixCLM matrix covector) := by
    rw [Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
    simp only [WarpedGraph.gradientPairing, coordinateGradient, base, hinverse,
      dotProduct, Matrix.mulVec, ← gradient_coordinate_apply, hvalueGradient, hgradient]
  have hprincipal : coordinateCoupledPrincipal base (profileLapse scale) height scalar 0 =
      rawCoordinatePrincipal scale hscale matrix prescribed covector := by
    unfold coordinateCoupledPrincipal rawCoordinatePrincipal
    have hraised : coordinateGradient base scalar 0 = WithLp.ofLp (Elliptic.matrixCLM matrix covector) := by
      funext row
      simp only [coordinateGradient, base, hinverse, ← gradient_coordinate_apply, hgradient,
        Elliptic.matrixCLM_apply]
    simp only [base, hinverse, height, hnorm, hraised, coordinateFluxWeight,
      rawCoordinateFluxWeight, rawCoordinateHeight]
  have htrace : coordinateTensorTrace base tensorField (profileLapse scale) height scalar 0 =
      ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        rawCoordinatePrincipal scale hscale matrix prescribed covector row column * tensor row column := by
    simp only [coordinateTensorTrace, tensorField, hprincipal]
  calc
    _ = density * (coordinateTensorTrace base tensorField (profileLapse scale) height scalar 0 -
        coordinateFluxWeight base (profileLapse scale) height scalar 0 *
          logarithmicSlope (profileLapse scale) (height 0) *
            coordinateAxialCoefficient base (profileLapse scale) height scalar 0 *
              WarpedGraph.gradientPairing base value scalar 0) := by
      simpa only [metricProfileSource, profileTensorSource, base, hinverse, tensorField,
        value, inner_zero_right, zero_add, hgradient, hvalueGradient] using h
    _ = _ := by
      rw [htrace, hpairing]
      simp only [coordinateFluxWeight, hnorm, height, coordinateAxialCoefficient,
        rawCoordinateSource, rawCoordinateFluxWeight, normSquareAxialCoefficient]

end

end JSPPenrose.CoupledWarp
