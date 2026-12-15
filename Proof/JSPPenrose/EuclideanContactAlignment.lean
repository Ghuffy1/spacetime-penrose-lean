module

public import JSPPenrose.CoupledCoordinateAxial
public import JSPPenrose.EuclideanTwoPointContact
public import JSPPenrose.BoundaryShearMetric
public import JSPPenrose.ScalarEnergyEstimate
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
A constant orthogonal change of coordinates aligns an actual two-point
contact. The pulled-back metric and scalar retain their metric slope.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EuclideanContactAlignment

noncomputable section

open Matrix
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

private theorem innerGradientRight (f : SpatialPoint → ℝ) (x v : SpatialPoint) :
    inner ℝ v (_root_.gradient f x) = fderiv ℝ f x v :=
  (real_inner_comm _ _).trans (_root_.inner_gradient_left (f := f) (x := x) (y := v))

abbrev Rotation := SpatialPoint ≃ₗᵢ[ℝ] SpatialPoint

def axis : SpatialPoint := EuclideanSpace.single 0 1

theorem axis_norm : ‖axis‖ = 1 := by
  simp only [axis, EuclideanSpace.single, PiLp.norm_single, norm_one]

theorem exists_rotation_to_axis (vector : SpatialPoint) (hnonzero : vector ≠ 0) :
    ∃ rotation : Rotation, rotation (‖vector‖⁻¹ • vector) = axis := by
  have hnorm : ‖‖vector‖⁻¹ • vector‖ = ‖axis‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hnonzero),axis_norm]
  exact ⟨(ℝ ∙ (‖vector‖⁻¹ • vector - axis))ᗮ.reflection,
    Submodule.reflection_sub hnorm⟩

def rotationMatrix (rotation : Rotation) : CovariantTensor :=
  BoundaryShear.derivativeMatrix (rotation.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)

theorem rotationMatrix_mulVec (rotation : Rotation) (vector : CartesianPoint) :
    rotationMatrix rotation *ᵥ vector =
      fun index => rotation (WithLp.toLp 2 vector) index :=
  BoundaryShear.derivativeMatrix_mulVec _ _

theorem rotationMatrix_transpose (rotation : Rotation) :
    (rotationMatrix rotation)ᵀ = rotationMatrix rotation.symm := by
  ext row column
  have hinner := rotation.inner_map_eq_flip (EuclideanSpace.single row 1)
    (EuclideanSpace.single column 1)
  change rotation (EuclideanSpace.single row 1) column = rotation.symm (EuclideanSpace.single column 1) row
  simpa only [Matrix.transpose_apply, BoundaryShear.derivativeMatrix_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    map_one, one_mul, RCLike.conj_to_real] using hinner

theorem rotationMatrix_symm_mul (rotation : Rotation) :
    rotationMatrix rotation.symm * rotationMatrix rotation = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro vector
  rw [← Matrix.mulVec_mulVec, rotationMatrix_mulVec, rotationMatrix_mulVec, Matrix.one_mulVec]
  change (fun index => rotation.symm (rotation (WithLp.toLp 2 vector)) index) = vector
  simp only [rotation.symm_apply_apply, PiLp.toLp_apply]

theorem rotationMatrix_mul_symm (rotation : Rotation) :
    rotationMatrix rotation * rotationMatrix rotation.symm = 1 := by
  simpa only [LinearIsometryEquiv.symm_symm] using rotationMatrix_symm_mul rotation.symm

def rotatedScalar (rotation : Rotation) (scalar : SpatialPoint → ℝ) : SpatialPoint → ℝ :=
  scalar ∘ rotation.symm

def rotatedMetric (rotation : Rotation) (base : TensorField) : TensorField := fun point =>
  (rotationMatrix rotation.symm)ᵀ * base (rotation.symm point) * rotationMatrix rotation.symm

theorem rotatedMetric_positive (rotation : Rotation) (base : TensorField) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef) :
    (rotatedMetric rotation base point).PosDef := by
  have hinjective := BoundaryShear.derivativeMatrix_injective
    (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint) rotation.symm.injective
  simpa only [rotatedMetric, rotationMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hpositive.conjTranspose_mul_mul_same hinjective

theorem rotatedMetric_inverse (rotation : Rotation) (base : TensorField) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef) :
    (rotatedMetric rotation base point)⁻¹ =
      rotationMatrix rotation * (base (rotation.symm point))⁻¹ * rotationMatrix rotation.symm := by
  letI := hpositive.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [rotatedMetric, rotationMatrix_transpose, LinearIsometryEquiv.symm_symm]
  calc
    _ = rotationMatrix rotation * base (rotation.symm point) *
        (rotationMatrix rotation.symm * rotationMatrix rotation) *
          (base (rotation.symm point))⁻¹ * rotationMatrix rotation.symm := by
      simp only [Matrix.mul_assoc]
    _ = rotationMatrix rotation *
        (base (rotation.symm point) * (base (rotation.symm point))⁻¹) *
          rotationMatrix rotation.symm := by
      simp only [rotationMatrix_symm_mul, Matrix.mul_one, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, rotationMatrix_mul_symm]

theorem gradient_rotatedScalar (rotation : Rotation) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    gradient (rotatedScalar rotation scalar) point =
      rotation (gradient scalar (rotation.symm point)) := by
  apply ext_inner_left ℝ
  intro vector
  have hderivative := hscalar.hasFDerivAt.comp point rotation.symm.toContinuousLinearEquiv.hasFDerivAt
  change HasFDerivAt (rotatedScalar rotation scalar)
    ((fderiv ℝ scalar (rotation.symm point)).comp
      (rotation.symm.toContinuousLinearEquiv : SpatialPoint →L[ℝ] SpatialPoint)) point at hderivative
  rw [innerGradientRight, hderivative.fderiv, ContinuousLinearMap.comp_apply]
  rw [← innerGradientRight]
  change inner ℝ (rotation.symm vector) (_root_.gradient scalar (rotation.symm point)) = _
  exact rotation.symm.inner_map_eq_flip _ _

theorem partials_rotatedScalar (rotation : Rotation) (scalar : SpatialPoint → ℝ)
    {point : SpatialPoint} (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    (fun index => partialDerivative index (rotatedScalar rotation scalar) point) =
      rotationMatrix rotation *ᵥ (fun index => partialDerivative index scalar (rotation.symm point)) := by
  rw [rotationMatrix_mulVec]
  have hvector : (WithLp.toLp 2 (fun index => partialDerivative index scalar (rotation.symm point)) :
      SpatialPoint) = gradient scalar (rotation.symm point) := by
    ext index
    exact (gradient_coordinate_apply scalar (rotation.symm point) index).symm
  rw [hvector, ← gradient_rotatedScalar rotation scalar hscalar]
  funext index
  exact (gradient_coordinate_apply (rotatedScalar rotation scalar) point index).symm

theorem coordinateGradient_rotatedMetric (rotation : Rotation) (base : TensorField)
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    coordinateGradient (rotatedMetric rotation base) (rotatedScalar rotation scalar) point =
      rotationMatrix rotation *ᵥ coordinateGradient base scalar (rotation.symm point) := by
  change (rotatedMetric rotation base point)⁻¹ *ᵥ
    (fun index => partialDerivative index (rotatedScalar rotation scalar) point) = _
  rw [rotatedMetric_inverse rotation base hpositive, partials_rotatedScalar rotation scalar hscalar]
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, rotationMatrix_symm_mul, Matrix.mul_one]
  exact (Matrix.mulVec_mulVec _ _ _).symm

theorem metricSlope_rotated (rotation : Rotation) (base : TensorField)
    (scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    WarpedGraph.gradientPairing (rotatedMetric rotation base) (rotatedScalar rotation scalar)
      (rotatedScalar rotation scalar) point =
        WarpedGraph.gradientPairing base scalar scalar (rotation.symm point) := by
  change (fun index => partialDerivative index (rotatedScalar rotation scalar) point) ⬝ᵥ
      coordinateGradient (rotatedMetric rotation base) (rotatedScalar rotation scalar) point = _
  rw [partials_rotatedScalar rotation scalar hscalar,
    coordinateGradient_rotatedMetric rotation base scalar hpositive hscalar,
    rotationMatrix_mulVec, rotationMatrix_mulVec]
  have hinner := rotation.inner_map_map
    (WithLp.toLp 2 (coordinateGradient base scalar (rotation.symm point)))
    (WithLp.toLp 2 (fun index => partialDerivative index scalar (rotation.symm point)))
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    dotProduct, WarpedGraph.gradientPairing] using hinner

theorem twoPointMaximum_rotated (rotation : Rotation) (scalar : SpatialPoint → ℝ)
    (modulus : ℝ → ℝ) (first second : SpatialPoint)
    (hmaximum : IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
      scalar pair.1 - scalar pair.2 - modulus ‖pair.1 - pair.2‖) (first, second)) :
    IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
      rotatedScalar rotation scalar pair.1 - rotatedScalar rotation scalar pair.2 -
        modulus ‖pair.1 - pair.2‖) (rotation first, rotation second) := by
  have hbase : IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
      scalar pair.1 - scalar pair.2 - modulus ‖pair.1 - pair.2‖)
      ((fun pair : SpatialPoint × SpatialPoint =>
        (rotation.symm pair.1, rotation.symm pair.2)) (rotation first, rotation second)) := by
    simpa only [rotation.symm_apply_apply] using hmaximum
  have h := hbase.comp_continuous (g := fun pair : SpatialPoint × SpatialPoint =>
      (rotation.symm pair.1,rotation.symm pair.2)) (b := (rotation first,rotation second))
    (((rotation.symm.continuous.comp continuous_fst).prodMk
      (rotation.symm.continuous.comp continuous_snd)).continuousAt)
  simpa only [Function.comp_def, rotatedScalar, rotation.symm_apply_apply,
    ← rotation.symm.map_sub, rotation.symm.norm_map] using h

theorem contact_partials_aligned (rotation : Rotation) (scalar : SpatialPoint → ℝ)
    (modulus : ℝ → ℝ) (first second : SpatialPoint) (hne : first ≠ second)
    (hfirst : ContDiffAt ℝ 2 scalar first) (hsecond : ContDiffAt ℝ 2 scalar second)
    (hmodulus : ContDiffAt ℝ 2 modulus ‖first - second‖)
    (hmaximum : IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
      scalar pair.1 - scalar pair.2 - modulus ‖pair.1 - pair.2‖) (first, second))
    (haligned : rotation (‖first - second‖⁻¹ • (first - second)) = axis) :
    (fun index => partialDerivative index (rotatedScalar rotation scalar) (rotation first)) =
        deriv modulus ‖first - second‖ • Pi.single 0 1 ∧
      (fun index => partialDerivative index (rotatedScalar rotation scalar) (rotation second)) =
        deriv modulus ‖first - second‖ • Pi.single 0 1 := by
  have hcontact := (euclidean_two_point_contact scalar modulus first second hne
    hfirst hsecond hmodulus hmaximum).2.1
  have hgradient (point : SpatialPoint)
      (hpoint : ∀ vector, fderiv ℝ scalar point vector = deriv modulus ‖first - second‖ *
        inner ℝ (‖first - second‖⁻¹ • (first - second)) vector) :
      gradient scalar point = deriv modulus ‖first - second‖ •
        (‖first - second‖⁻¹ • (first - second)) := by
    apply ext_inner_left ℝ
    intro vector
    rw [innerGradientRight, hpoint]
    simp only [real_inner_smul_right, real_inner_comm]
  have hfirstGradient := hgradient first (fun vector => (hcontact vector).1)
  have hsecondGradient := hgradient second (fun vector => (hcontact vector).2)
  have htransform (point : SpatialPoint) (hpoint : DifferentiableAt ℝ scalar point)
      (hpointGradient : gradient scalar point = deriv modulus ‖first - second‖ •
        (‖first - second‖⁻¹ • (first - second))) :
      (fun index => partialDerivative index (rotatedScalar rotation scalar) (rotation point)) =
        deriv modulus ‖first - second‖ • Pi.single 0 1 := by
    have hdiff : DifferentiableAt ℝ scalar (rotation.symm (rotation point)) := by
      simpa only [rotation.symm_apply_apply] using hpoint
    have h := gradient_rotatedScalar rotation scalar hdiff
    rw [rotation.symm_apply_apply, hpointGradient, map_smul, haligned] at h
    funext index
    have hentry := congrArg (fun vector : SpatialPoint => vector index) h
    simpa only [gradient_coordinate_apply, axis, PiLp.smul_apply, Pi.smul_apply,
      EuclideanSpace.single, PiLp.single_apply, Pi.single_apply] using hentry
  exact ⟨htransform first (hfirst.differentiableAt (by norm_num)) hfirstGradient,
    htransform second (hsecond.differentiableAt (by norm_num)) hsecondGradient⟩

theorem axialCoefficient_rotated (rotation : Rotation) (base : TensorField)
    (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    CoupledWarp.coordinateAxialCoefficient (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) point =
        CoupledWarp.coordinateAxialCoefficient base lapse height scalar (rotation.symm point) := by
  unfold CoupledWarp.coordinateAxialCoefficient
  rw [metricSlope_rotated rotation base scalar hpositive hscalar]
  rfl

theorem coupledPrincipal_rotated (rotation : Rotation) (base : TensorField)
    (lapse : ℝ → ℝ) (height scalar : SpatialPoint → ℝ) {point : SpatialPoint}
    (hpositive : (base (rotation.symm point)).PosDef)
    (hscalar : DifferentiableAt ℝ scalar (rotation.symm point)) :
    CoupledWarp.coordinateCoupledPrincipal (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) point =
        rotationMatrix rotation *
          CoupledWarp.coordinateCoupledPrincipal base lapse height scalar (rotation.symm point) *
            rotationMatrix rotation.symm := by
  have hnorm := metricSlope_rotated rotation base scalar hpositive hscalar
  have hweight : CoupledWarp.coordinateFluxWeight (rotatedMetric rotation base) lapse
      (rotatedScalar rotation height) (rotatedScalar rotation scalar) point =
        CoupledWarp.coordinateFluxWeight base lapse height scalar (rotation.symm point) := by
    unfold CoupledWarp.coordinateFluxWeight
    rw [hnorm]
    rfl
  have houter (vector : CartesianPoint) :
      rotationMatrix rotation * Matrix.vecMulVec vector vector * rotationMatrix rotation.symm =
        Matrix.vecMulVec (rotationMatrix rotation *ᵥ vector) (rotationMatrix rotation *ᵥ vector) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← rotationMatrix_transpose,
      Matrix.vecMul_transpose]
  unfold CoupledWarp.coordinateCoupledPrincipal
  rw [hnorm, hweight, rotatedMetric_inverse rotation base hpositive,
    coordinateGradient_rotatedMetric rotation base scalar hpositive hscalar]
  simp only [rotatedScalar, Function.comp_apply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, houter]

theorem exists_aligned_contact (base : TensorField) (lapse : ℝ → ℝ)
    (height scalar : SpatialPoint → ℝ) (modulus : ℝ → ℝ)
    (first second : SpatialPoint) (hne : first ≠ second)
    (hfirst : ContDiffAt ℝ 2 scalar first) (hsecond : ContDiffAt ℝ 2 scalar second)
    (hmodulus : ContDiffAt ℝ 2 modulus ‖first - second‖)
    (hmaximum : IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
      scalar pair.1 - scalar pair.2 - modulus ‖pair.1 - pair.2‖) (first, second))
    (hbaseFirst : (base first).PosDef) (hbaseSecond : (base second).PosDef)
    (hlapse : ∀ time, 0 < lapse time) (hmonotone : Monotone lapse)
    (hderivative : deriv modulus ‖first - second‖ ≠ 0) :
    ∃ rotation : Rotation,
      ‖rotation first - rotation second‖⁻¹ • (rotation first - rotation second) = axis ∧
      IsLocalMax (fun pair : SpatialPoint × SpatialPoint =>
        rotatedScalar rotation scalar pair.1 - rotatedScalar rotation scalar pair.2 -
          modulus ‖pair.1 - pair.2‖) (rotation first, rotation second) ∧
      ∀ point ∈ ({first, second} : Set SpatialPoint),
        (rotatedMetric rotation base (rotation point)).PosDef ∧
        CoupledWarp.coordinateCoupledPrincipal (rotatedMetric rotation base) lapse
          (rotatedScalar rotation height) (rotatedScalar rotation scalar) (rotation point) =
            AxialSchur.modifiedMatrix ((rotatedMetric rotation base (rotation point))⁻¹)
              (CoupledWarp.coordinateAxialCoefficient base lapse height scalar point) := by
  obtain ⟨rotation, haligned⟩ := exists_rotation_to_axis (first - second) (sub_ne_zero.mpr hne)
  have hpartials := contact_partials_aligned rotation scalar modulus first second hne
    hfirst hsecond hmodulus hmaximum haligned
  refine ⟨rotation, ?_, twoPointMaximum_rotated rotation scalar modulus first second hmaximum, ?_⟩
  · rw [← rotation.map_sub, rotation.norm_map, ← map_smul]
    exact haligned
  · intro point hpoint
    have hchoices : point = first ∨ point = second := by simpa only [Set.mem_insert_iff,
      Set.mem_singleton_iff] using hpoint
    have hpositive : (base (rotation.symm (rotation point))).PosDef := by
      rw [rotation.symm_apply_apply]
      rcases hchoices with rfl | rfl
      · exact hbaseFirst
      · exact hbaseSecond
    have hdiff : DifferentiableAt ℝ scalar (rotation.symm (rotation point)) := by
      rw [rotation.symm_apply_apply]
      rcases hchoices with rfl | rfl
      · exact hfirst.differentiableAt (by norm_num)
      · exact hsecond.differentiableAt (by norm_num)
    have hpartial : (fun index => partialDerivative index (rotatedScalar rotation scalar)
        (rotation point)) = deriv modulus ‖first - second‖ • Pi.single 0 1 := by
      rcases hchoices with rfl | rfl
      · exact hpartials.1
      · exact hpartials.2
    have htransformed := rotatedMetric_positive rotation base hpositive
    refine ⟨htransformed, ?_⟩
    rw [CoupledWarp.coordinatePrincipal_eq_schur_of_aligned_slope
      (rotatedMetric rotation base) lapse (rotatedScalar rotation height)
      (rotatedScalar rotation scalar) htransformed hlapse hmonotone
      (deriv modulus ‖first - second‖) hderivative hpartial]
    rw [axialCoefficient_rotated rotation base lapse height scalar hpositive hdiff,
      rotation.symm_apply_apply]

end

end JSPPenrose.EuclideanContactAlignment
