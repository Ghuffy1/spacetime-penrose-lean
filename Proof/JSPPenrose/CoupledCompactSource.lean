module

public import JSPPenrose.CompactRotatedCoefficients
public import JSPPenrose.CoupledViscousCoordinatePrincipal
public import JSPPenrose.CoupledInverseFluxBound

/-!
The actual coordinate trace equation supplies a viscosity-uniform source
bound after normalization, on the same compact set and in every rotation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CoupledWarp

noncomputable section

open Matrix Set
open EuclideanContactAlignment
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

def coordinateTensorTrace (base tensor : TensorField) (lapse : ℝ → ℝ)
    (height scalar : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, ∑ column : SpatialIndex,
    coordinateCoupledPrincipal base lapse height scalar point row column * tensor point row column

theorem coordinate_trace_equation_normalized
    (base tensor : TensorField) (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ)
    (point : SpatialPoint) (viscosity load : ℝ)
    (hweight : coordinateFluxWeight base lapse height scalar point + viscosity ≠ 0)
    (hequation : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coordinateCoupledPrincipal base lapse height scalar point row column *
        (tensor point row column + coordinateFluxWeight base lapse height scalar point *
          coordinateHessian base scalar point row column)) + viscosity *
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (base point)⁻¹ row column * coordinateHessian base scalar point row column) = load) :
    (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row column *
        coordinateHessian base scalar point row column) =
      (load - coordinateTensorTrace base tensor lapse height scalar point) /
        (coordinateFluxWeight base lapse height scalar point + viscosity) := by
  have hterm (row column : SpatialIndex) :
      coordinateCoupledPrincipal base lapse height scalar point row column *
        (tensor point row column + coordinateFluxWeight base lapse height scalar point *
          coordinateHessian base scalar point row column) =
      coordinateCoupledPrincipal base lapse height scalar point row column * tensor point row column +
        coordinateFluxWeight base lapse height scalar point *
          (coordinateCoupledPrincipal base lapse height scalar point row column *
            coordinateHessian base scalar point row column) := by ring
  have hsplit : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coordinateCoupledPrincipal base lapse height scalar point row column *
        (tensor point row column + coordinateFluxWeight base lapse height scalar point *
          coordinateHessian base scalar point row column)) =
      coordinateTensorTrace base tensor lapse height scalar point +
        coordinateFluxWeight base lapse height scalar point *
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            coordinateCoupledPrincipal base lapse height scalar point row column *
              coordinateHessian base scalar point row column) := by
    simp_rw [hterm]
    simp only [coordinateTensorTrace, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsplit] at hequation
  have hnormalizedTerm (row column : SpatialIndex) :
      coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row column *
        coordinateHessian base scalar point row column =
      (coordinateFluxWeight base lapse height scalar point + viscosity)⁻¹ *
        (coordinateFluxWeight base lapse height scalar point *
          (coordinateCoupledPrincipal base lapse height scalar point row column *
            coordinateHessian base scalar point row column) + viscosity *
          ((base point)⁻¹ row column * coordinateHessian base scalar point row column)) := by
    simp only [coordinateViscousCoupledPrincipal, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hprincipal : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      coordinateViscousCoupledPrincipal base lapse height scalar viscosity point row column *
        coordinateHessian base scalar point row column) =
      (coordinateFluxWeight base lapse height scalar point + viscosity)⁻¹ *
        (coordinateFluxWeight base lapse height scalar point *
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            coordinateCoupledPrincipal base lapse height scalar point row column *
              coordinateHessian base scalar point row column) + viscosity *
          (∑ row : SpatialIndex, ∑ column : SpatialIndex,
            (base point)⁻¹ row column * coordinateHessian base scalar point row column)) := by
    simp_rw [hnormalizedTerm]
    simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_assoc]
  rw [hprincipal]
  apply (eq_div_iff hweight).mpr
  calc
    _ = coordinateFluxWeight base lapse height scalar point *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          coordinateCoupledPrincipal base lapse height scalar point row column *
            coordinateHessian base scalar point row column) + viscosity *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * coordinateHessian base scalar point row column) := by
      field_simp [hweight]
    _ = _ := by linarith only [hequation]

private theorem tensorTrace_bound (base tensor : TensorField) (lapse : ℝ → ℝ)
    (height scalar : SpatialPoint → ℝ) (point : SpatialPoint) (entryBound tensorBound : ℝ)
    (hentryBound : 0 ≤ entryBound)
    (hentry : ∀ row column,
      |coordinateCoupledPrincipal base lapse height scalar point row column| ≤ entryBound)
    (htensor : ‖tensor point‖ ≤ tensorBound) :
    |coordinateTensorTrace base tensor lapse height scalar point| ≤ 9 * entryBound * tensorBound := by
  have hterm (row column : SpatialIndex) :
      |coordinateCoupledPrincipal base lapse height scalar point row column * tensor point row column| ≤
        entryBound * tensorBound := by
    rw [abs_mul]
    have bound : |tensor point row column| ≤ ‖tensor point‖ := by
      simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm (tensor point) (i := row) (j := column)
    exact mul_le_mul (hentry row column) (bound.trans htensor) (abs_nonneg _) hentryBound
  unfold coordinateTensorTrace
  calc
    _ ≤ ∑ row : SpatialIndex, |∑ column : SpatialIndex,
        coordinateCoupledPrincipal base lapse height scalar point row column * tensor point row column| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        |coordinateCoupledPrincipal base lapse height scalar point row column * tensor point row column| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex, entryBound * tensorBound :=
      Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hterm row column
    _ = _ := by norm_num [SpatialIndex, Fin.sum_univ_succ] <;> ring

private theorem original_entry_bound_of_rotated (rotation : Rotation) (matrix : CovariantTensor)
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hrotated : ∀ row column,
      |(rotationMatrix rotation * matrix * rotationMatrix rotation.symm) row column| ≤ bound) :
    ∀ row column, |matrix row column| ≤ 9 * bound := by
  have hnorm : ‖rotationMatrix rotation * matrix * rotationMatrix rotation.symm‖ ≤ bound :=
    (Matrix.norm_le_iff hbound).mpr fun row column => by
      simpa only [Real.norm_eq_abs] using hrotated row column
  have hcancel : rotationMatrix rotation.symm *
      (rotationMatrix rotation * matrix * rotationMatrix rotation.symm) * rotationMatrix rotation = matrix := by
    calc
      _ = (rotationMatrix rotation.symm * rotationMatrix rotation) * matrix *
          (rotationMatrix rotation.symm * rotationMatrix rotation) := by
        simp only [Matrix.mul_assoc]
      _ = matrix := by rw [rotationMatrix_symm_mul, Matrix.one_mul, Matrix.mul_one]
  have hestimate := rotation_conjugate_norm_le rotation.symm
    (rotationMatrix rotation * matrix * rotationMatrix rotation.symm)
  rw [LinearIsometryEquiv.symm_symm, hcancel] at hestimate
  intro row column
  have bound : |matrix row column| ≤ ‖matrix‖ := by
    simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_norm matrix (i := row) (j := column)
  exact bound.trans
      (hestimate.trans (mul_le_mul_of_nonneg_left hnorm (by norm_num)))

theorem exists_compact_normalized_source_bound (base tensor : TensorField)
    (prescribed : SpatialPoint → ℝ) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (htensor : ContinuousOn tensor region)
    (hprescribed : ContinuousOn prescribed region)
    (scale upper connectionBound loadBound : ℝ) (hscale : 0 < scale)
    (hupper : 0 < upper) (hconnectionBound : 0 ≤ connectionBound) (hloadBound : 0 ≤ loadBound)
    (hpositive : ∀ point ∈ region, (base point).PosDef)
    (hinverse : ∀ (rotation : Rotation) point, point ∈ region → ∀ vector : CartesianPoint,
      vector ⬝ᵥ ((rotatedMetric rotation base (rotation point))⁻¹ *ᵥ vector) ≤
        upper * (vector ⬝ᵥ vector))
    (hconnection : ∀ point ∈ region, connectionSize base point ≤ connectionBound) :
    ∃ sourceConstant : ℝ, 0 < sourceConstant ∧
      ∀ viscosity : ℝ, 0 ≤ viscosity → ∀ (rotation : Rotation) point, point ∈ region →
      ∀ height scalar : SpatialPoint → ℝ, ContDiffAt ℝ 2 scalar point →
      ∀ amplitude : ℝ, 0 < amplitude →
      (fun index => partialDerivative index (rotatedScalar rotation scalar) (rotation point)) =
        amplitude • (Pi.single (0 : SpatialIndex) (1 : ℝ)) →
      heightResidual (profileLapse scale) (WarpedGraph.gradientPairing base scalar scalar point)
        (height point) = prescribed point →
      ∀ load : ℝ, |load| ≤ loadBound →
      (∑ row : SpatialIndex, ∑ column : SpatialIndex,
        coordinateCoupledPrincipal base (profileLapse scale) height scalar point row column *
          (tensor point row column + coordinateFluxWeight base (profileLapse scale) height scalar point *
            coordinateHessian base scalar point row column)) + viscosity *
        (∑ row : SpatialIndex, ∑ column : SpatialIndex,
          (base point)⁻¹ row column * coordinateHessian base scalar point row column) = load →
      |AxialSchur.coordinateContraction
        (coordinateViscousCoupledPrincipal (rotatedMetric rotation base) (profileLapse scale)
          (rotatedScalar rotation height) (rotatedScalar rotation scalar) viscosity (rotation point))
        (fderiv ℝ (fderiv ℝ (rotatedScalar rotation scalar)) (rotation point))| ≤
          sourceConstant * (1 + amplitude) := by
  obtain ⟨rawTensorBound, hrawTensor⟩ := hcompact.exists_bound_of_continuousOn htensor
  obtain ⟨rawValueBound, hrawValue⟩ := hcompact.exists_bound_of_continuousOn hprescribed
  let tensorBound : ℝ := |rawTensorBound| + 1
  let valueBound : ℝ := |rawValueBound| + 1
  let slopeFactor : ℝ := 1 + Real.sqrt upper
  let numeratorBound : ℝ := loadBound + 81 * upper * tensorBound
  let sourceConstant : ℝ :=
    numeratorBound * inverseFluxBound scale valueBound * slopeFactor + 9 * upper * connectionBound + 1
  have htensorBound : 0 < tensorBound := by dsimp [tensorBound]; positivity
  have hvalueBound : 0 ≤ valueBound := by dsimp [valueBound]; positivity
  have hnumerator : 0 ≤ numeratorBound := by dsimp [numeratorBound]; positivity
  have hinverseFluxPositive := inverseFluxBound_pos scale valueBound
  refine ⟨sourceConstant, by dsimp [sourceConstant, slopeFactor]; positivity, ?_⟩
  intro viscosity hviscosity rotation point hpoint height scalar hscalar amplitude hamplitude haligned hheight load hload hequation
  let rotatedBase := rotatedMetric rotation base
  let rotatedHeight := rotatedScalar rotation height
  let rotatedFunction := rotatedScalar rotation scalar
  have hbase := hpositive point hpoint
  have hrotated : (rotatedBase (rotation point)).PosDef :=
    rotatedMetric_positive rotation base (by simpa only [rotation.symm_apply_apply] using hbase)
  have hdifferentiable : DifferentiableAt ℝ scalar (rotation.symm (rotation point)) := by
    simpa only [rotation.symm_apply_apply] using hscalar.differentiableAt (by norm_num)
  have hrotation := coupledPrincipal_rotated rotation base (profileLapse scale) height scalar
    (point := rotation point) (by simpa only [rotation.symm_apply_apply] using hbase) hdifferentiable
  have hviscousRotation := viscousPrincipal_rotated rotation base (profileLapse scale) height scalar viscosity
    (point := rotation point) (by simpa only [rotation.symm_apply_apply] using hbase) hdifferentiable
  simp only [rotation.symm_apply_apply] at hrotation hviscousRotation
  have hnorm := coordinateSquaredSlope_nonneg base scalar hbase
  have hrotatedNorm := coordinateSquaredSlope_nonneg rotatedBase rotatedFunction hrotated
  have hslopeRotated : WarpedGraph.gradientPairing rotatedBase rotatedFunction rotatedFunction
      (rotation point) = WarpedGraph.gradientPairing base scalar scalar point := by
    simpa only [rotation.symm_apply_apply, rotatedBase, rotatedFunction] using
      metricSlope_rotated rotation base scalar
        (point := rotation point) (by simpa only [rotation.symm_apply_apply] using hbase) hdifferentiable
  have hrotatedHeight : heightResidual (profileLapse scale)
      (WarpedGraph.gradientPairing rotatedBase rotatedFunction rotatedFunction (rotation point))
        (rotatedHeight (rotation point)) = prescribed point := by
    rw [hslopeRotated]
    simpa only [rotatedHeight, rotatedScalar, Function.comp_apply,
      rotation.symm_apply_apply] using hheight
  have hchi : 0 < coordinateAxialCoefficient rotatedBase (profileLapse scale) rotatedHeight
      rotatedFunction (rotation point) ∧
      coordinateAxialCoefficient rotatedBase (profileLapse scale) rotatedHeight
        rotatedFunction (rotation point) ≤ 1 := by
    have h := profileMatrixViscousAxial_bounds scale hscale (rotatedBase (rotation point))⁻¹
      (prescribed point) (fun index => partialDerivative index rotatedFunction (rotation point)) 0
      hrotatedNorm (by norm_num)
    rw [← coordinateViscousAxial_eq_profileMatrix rotatedBase rotatedHeight (fun _ => prescribed point)
      rotatedFunction hrotated scale 0 hscale hrotatedHeight] at h
    simpa only [coordinateViscousAxialCoefficient,
      normSquareViscousAxialCoefficient_zero_viscosity (profileLapse scale) (profileLapse_pos scale)
        _ _ hrotatedNorm, coordinateAxialCoefficient, normSquareAxialCoefficient] using h
  have hnu : 0 < coordinateViscousAxialCoefficient rotatedBase (profileLapse scale) rotatedHeight
      rotatedFunction viscosity (rotation point) ∧
      coordinateViscousAxialCoefficient rotatedBase (profileLapse scale) rotatedHeight
        rotatedFunction viscosity (rotation point) ≤ 1 := by
    have h := normSquareViscousAxialCoefficient_bounds (profileLapse scale) (profileLapse_pos scale)
      (profileLapse_monotone hscale.le) (rotatedHeight (rotation point))
      (WarpedGraph.gradientPairing rotatedBase rotatedFunction rotatedFunction (rotation point)) viscosity
      hrotatedNorm hviscosity
    exact ⟨hchi.1.trans_le h.1, h.2⟩
  have hA := coordinatePrincipal_eq_schur_of_aligned_slope rotatedBase (profileLapse scale)
    rotatedHeight rotatedFunction hrotated (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      amplitude hamplitude.ne' haligned
  have hAnu := coordinateViscousPrincipal_eq_schur_of_aligned_slope rotatedBase (profileLapse scale)
    rotatedHeight rotatedFunction hrotated (profileLapse_pos scale) (profileLapse_monotone hscale.le)
      amplitude viscosity hamplitude.ne' hviscosity haligned
  have hAentry : ∀ row column,
      |coordinateCoupledPrincipal base (profileLapse scale) height scalar point row column| ≤ 9 * upper := by
    apply original_entry_bound_of_rotated rotation _ upper hupper.le
    intro row column
    rw [← hrotation, hA]
    exact modifiedMatrix_entry_bound _ hrotated.inv _ upper hchi.1 hchi.2 hupper.le
      (hinverse rotation point hpoint) row column
  have hAnuEntry : ∀ row column,
      |coordinateViscousCoupledPrincipal base (profileLapse scale) height scalar viscosity point row column| ≤ 9 * upper := by
    apply original_entry_bound_of_rotated rotation _ upper hupper.le
    intro row column
    rw [← hviscousRotation, hAnu]
    exact modifiedMatrix_entry_bound _ hrotated.inv _ upper hnu.1 hnu.2 hupper.le
      (hinverse rotation point hpoint) row column
  have hnormEq : WarpedGraph.gradientPairing base scalar scalar point =
      (fun index => partialDerivative index rotatedFunction (rotation point)) ⬝ᵥ
        ((rotatedBase (rotation point))⁻¹ *ᵥ
          (fun index => partialDerivative index rotatedFunction (rotation point))) := by
    change WarpedGraph.gradientPairing base scalar scalar point =
      WarpedGraph.gradientPairing rotatedBase rotatedFunction rotatedFunction (rotation point)
    exact hslopeRotated.symm
  have hnormUpper : WarpedGraph.gradientPairing base scalar scalar point ≤ upper * amplitude ^ 2 := by
    rw [hnormEq]
    apply (hinverse rotation point hpoint _).trans_eq
    change upper * ((fun i => partialDerivative i (rotatedScalar rotation scalar) (rotation point)) ⬝ᵥ
      (fun i => partialDerivative i (rotatedScalar rotation scalar) (rotation point))) = _
    rw [haligned]
    simp [Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_succ, pow_two]
  have hsqrt : Real.sqrt (WarpedGraph.gradientPairing base scalar scalar point) ≤
      Real.sqrt upper * amplitude := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hamplitude.le, ?_⟩
    rw [mul_pow, Real.sq_sqrt hupper.le]
    exact hnormUpper
  have hweight : 0 < coordinateFluxWeight base (profileLapse scale) height scalar point := by
    unfold coordinateFluxWeight normSquareFluxWeight
    exact div_pos (profileLapse_pos scale _) (Real.sqrt_pos.mpr (by positivity))
  have hinverseWeight : 1 / coordinateFluxWeight base (profileLapse scale) height scalar point ≤
      inverseFluxBound scale valueBound * slopeFactor * (1 + amplitude) := by
    have hvalue : -valueBound ≤ prescribed point := by
      have h := hrawValue point hpoint
      rw [Real.norm_eq_abs] at h
      dsimp only [valueBound]
      linarith [neg_abs_le (prescribed point), le_abs_self rawValueBound]
    have h := profileHeight_inverse_flux_le hscale hvalueBound
      (prescribed point, Real.sqrt (WarpedGraph.gradientPairing base scalar scalar point)) hvalue
    have hheightEq := coordinateProfileHeight_eq base scalar hbase scale hscale
      (height point) (prescribed point) hheight
    rw [← hheightEq] at h
    have hweightEq : fluxWeight (profileLapse scale) (height point)
        (Real.sqrt (WarpedGraph.gradientPairing base scalar scalar point)) =
        coordinateFluxWeight base (profileLapse scale) height scalar point := by
      simp only [fluxWeight, heightDenominator, coordinateFluxWeight, normSquareFluxWeight,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hnorm]
    rw [hweightEq, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at h
    apply h.trans
    dsimp only [slopeFactor]
    have hslopeScale : 1 + Real.sqrt (WarpedGraph.gradientPairing base scalar scalar point) ≤
        (1 + Real.sqrt upper) * (1 + amplitude) := by
      nlinarith [Real.sqrt_nonneg upper, hamplitude.le]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hslopeScale
      (inverseFluxBound_pos scale valueBound).le
  have htensorAt : ‖tensor point‖ ≤ tensorBound :=
    (hrawTensor point hpoint).trans ((le_abs_self rawTensorBound).trans
      (le_add_of_nonneg_right zero_le_one))
  have htrace := tensorTrace_bound base tensor (profileLapse scale) height scalar point
    (9 * upper) tensorBound (by positivity) hAentry htensorAt
  have hnormalized : |(load - coordinateTensorTrace base tensor (profileLapse scale) height scalar point) /
      (coordinateFluxWeight base (profileLapse scale) height scalar point + viscosity)| ≤
      numeratorBound * inverseFluxBound scale valueBound * slopeFactor * (1 + amplitude) := by
    have hnumeratorAt : |load - coordinateTensorTrace base tensor (profileLapse scale) height scalar point| ≤
        numeratorBound := (abs_sub _ _).trans (by dsimp only [numeratorBound]; nlinarith only [hload, htrace])
    rw [abs_div, abs_of_pos (add_pos_of_pos_of_nonneg hweight hviscosity)]
    calc
      _ ≤ numeratorBound / (coordinateFluxWeight base (profileLapse scale) height scalar point + viscosity) :=
        div_le_div_of_nonneg_right hnumeratorAt (add_nonneg hweight.le hviscosity)
      _ ≤ numeratorBound / coordinateFluxWeight base (profileLapse scale) height scalar point :=
        div_le_div_of_nonneg_left hnumerator hweight (le_add_of_nonneg_right hviscosity)
      _ = numeratorBound * (1 / coordinateFluxWeight base (profileLapse scale) height scalar point) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hinverseWeight hnumerator
  have hnormalizedEquation := coordinate_trace_equation_normalized base tensor (profileLapse scale)
    height scalar point viscosity load (add_pos_of_pos_of_nonneg hweight hviscosity).ne' hequation
  have hgradient : ‖gradient scalar point‖ = amplitude := by
    have h := gradient_rotatedScalar rotation scalar hdifferentiable
    have halignedVector : gradient rotatedFunction (rotation point) = amplitude • axis := by
      ext index
      simpa only [gradient_coordinate_apply, rotatedFunction, axis, EuclideanSpace.single,
        PiLp.smul_apply, PiLp.single_apply, Pi.smul_apply,Pi.single_apply] using congrFun haligned index
    have hnorm := congrArg norm h
    simp only [rotation.symm_apply_apply, rotation.norm_map] at hnorm
    rw [← hnorm, ← show rotatedFunction = rotatedScalar rotation scalar from rfl, halignedVector,
      norm_smul, Real.norm_eq_abs, abs_of_pos hamplitude, axis_norm, mul_one]
  have hsource := rotated_source_bound_of_covariant_equation rotation base scalar
    (coordinateViscousCoupledPrincipal base (profileLapse scale) height scalar viscosity point) hscalar
      _ (numeratorBound * inverseFluxBound scale valueBound * slopeFactor)
      (9 * upper) connectionBound (by positivity) (by positivity) hconnectionBound
      hnormalizedEquation (by simpa only [hgradient, mul_assoc] using hnormalized) hAnuEntry
      (hconnection point hpoint)
  rw [← hviscousRotation, hgradient] at hsource
  apply hsource.trans
  dsimp only [sourceConstant]
  nlinarith only [show 0 ≤ 1 + amplitude by linarith]

end

end JSPPenrose.CoupledWarp
