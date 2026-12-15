module

public import JSPPenrose.CoordinateConstraints
public import JSPPenrose.SurfaceMetricCalculus

/-!
The block metric and tensor of a three-dimensional collar with normal
coordinate zero. The remaining coordinates are indexed by Fin 2.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix
open scoped BigOperators ContDiff Matrix.Norms.Elementwise

abbrev LeafMatrix := SurfaceCalculus.MetricMatrix
abbrev LeafMetricField := SpatialPoint → LeafMatrix
abbrev LeafCovectorField := SpatialPoint → Fin 2 → ℝ

def blockTensor (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) : CovariantTensor :=
  Fin.cases (Fin.cases normal mixed) (fun first => Fin.cases (mixed first) (tangent first))

@[simp] theorem blockTensor_zero_zero (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix) :
    blockTensor normal mixed tangent 0 0 = normal := rfl

@[simp] theorem blockTensor_zero_succ (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix)
    (index : Fin 2) : blockTensor normal mixed tangent 0 index.succ = mixed index := rfl

@[simp] theorem blockTensor_succ_zero (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix)
    (index : Fin 2) : blockTensor normal mixed tangent index.succ 0 = mixed index := rfl

@[simp] theorem blockTensor_succ_succ (normal : ℝ) (mixed : Fin 2 → ℝ) (tangent : LeafMatrix)
    (first second : Fin 2) : blockTensor normal mixed tangent first.succ second.succ = tangent first second := rfl

def blockMetric (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField) : TensorField :=
  fun point => blockTensor (lapse point ^ 2) 0 (leaf point)

def blockInverse (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField) : TensorField :=
  fun point => blockTensor ((lapse point)⁻¹ ^ 2) 0 (leaf point)⁻¹

def collarTensor (lapse coefficient normalCorrection : SpatialPoint → ℝ)
    (mixed : LeafCovectorField) (leaf : LeafMetricField) : TensorField :=
  fun point => blockTensor
    (lapse point ^ 2 * coefficient point + lapse point * normalCorrection point)
    (fun index => lapse point * mixed point index) (coefficient point • leaf point)

def unitNormal (lapse : SpatialPoint → ℝ) (point : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (Fin.cons (lapse point)⁻¹ (fun _ : Fin 2 => 0))

def leafCovectorNormSq (leaf : LeafMetricField) (mixed : LeafCovectorField) (point : SpatialPoint) : ℝ :=
  ∑ first, ∑ second, (leaf point)⁻¹ first second * mixed point first * mixed point second

def tensorPairing (tensor : CovariantTensor) (first second : SpatialPoint) : ℝ :=
  ∑ row, ∑ column, tensor row column * first row * second column

theorem blockMetric_symmetric (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField)
    (point : SpatialPoint) (hleaf : ∀ first second, leaf point first second = leaf point second first) :
    ∀ first second, blockMetric lapse leaf point first second = blockMetric lapse leaf point second first := by
  intro first second
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases rfl (fun _ => rfl) second
  · refine Fin.cases rfl (fun second => hleaf first second) second

theorem blockMetric_det (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField) (point : SpatialPoint) :
    (blockMetric lapse leaf point).det = lapse point ^ 2 * (leaf point).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  change blockTensor (lapse point ^ 2) 0 (leaf point) 0 0 *
      blockTensor (lapse point ^ 2) 0 (leaf point) (0 : Fin 2).succ (0 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (1 : Fin 2).succ (1 : Fin 2).succ -
    blockTensor (lapse point ^ 2) 0 (leaf point) 0 0 *
      blockTensor (lapse point ^ 2) 0 (leaf point) (0 : Fin 2).succ (1 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (1 : Fin 2).succ (0 : Fin 2).succ -
    blockTensor (lapse point ^ 2) 0 (leaf point) 0 (0 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (0 : Fin 2).succ 0 *
      blockTensor (lapse point ^ 2) 0 (leaf point) (1 : Fin 2).succ (1 : Fin 2).succ +
    blockTensor (lapse point ^ 2) 0 (leaf point) 0 (0 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (0 : Fin 2).succ (1 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (1 : Fin 2).succ 0 +
    blockTensor (lapse point ^ 2) 0 (leaf point) 0 (1 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (0 : Fin 2).succ 0 *
      blockTensor (lapse point ^ 2) 0 (leaf point) (1 : Fin 2).succ (0 : Fin 2).succ -
    blockTensor (lapse point ^ 2) 0 (leaf point) 0 (1 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (0 : Fin 2).succ (0 : Fin 2).succ *
      blockTensor (lapse point ^ 2) 0 (leaf point) (1 : Fin 2).succ 0 = _
  simp only [blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
    blockTensor_succ_succ, Pi.zero_apply, zero_mul, mul_zero, sub_zero, add_zero]
  ring

theorem blockMetric_det_pos (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) (hleaf : 0 < (leaf point).det) :
    0 < (blockMetric lapse leaf point).det := by
  rw [blockMetric_det]
  exact mul_pos (sq_pos_of_ne_zero hlapse) hleaf

theorem blockMetric_inverse (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) (hleaf : (leaf point).det ≠ 0) :
    (blockMetric lapse leaf point)⁻¹ = blockInverse lapse leaf point := by
  apply Matrix.inv_eq_left_inv
  ext first second
  refine Fin.cases ?_ (fun first => ?_) first
  · refine Fin.cases ?_ (fun second => ?_) second
    · simp only [Matrix.mul_apply, Fin.sum_univ_succ, blockInverse, blockMetric,
        blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Matrix.one_apply_eq]
      field_simp [hlapse]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockInverse, blockMetric, Matrix.one_apply,
        (Fin.succ_ne_zero second).symm]
  · refine Fin.cases ?_ (fun second => ?_) second
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockInverse, blockMetric]
    · have hinverse := congrArg (fun matrix : LeafMatrix => matrix first second)
        (Matrix.nonsing_inv_mul (leaf point) (isUnit_iff_ne_zero.mpr hleaf))
      simpa [Matrix.mul_apply, Fin.sum_univ_succ, blockInverse, blockMetric,
        Matrix.one_apply] using hinverse

theorem blockMetric_normal_pairing (lapse : SpatialPoint → ℝ) (leaf : LeafMetricField)
    (point : SpatialPoint) (hlapse : lapse point ≠ 0) :
    tensorPairing (blockMetric lapse leaf point) (unitNormal lapse point) (unitNormal lapse point) = 1 := by
  simp [tensorPairing, blockMetric, unitNormal, PiLp.toLp_apply, Fin.sum_univ_succ]
  field_simp [hlapse] <;> ring

theorem collarTensor_normal_pairing (lapse coefficient normalCorrection : SpatialPoint → ℝ)
    (mixed : LeafCovectorField) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) :
    tensorPairing (collarTensor lapse coefficient normalCorrection mixed leaf point)
      (unitNormal lapse point) (unitNormal lapse point) =
        coefficient point + normalCorrection point / lapse point := by
  simp [tensorPairing, collarTensor, unitNormal, PiLp.toLp_apply, Fin.sum_univ_succ]
  field_simp [hlapse] <;> ring

theorem collarTensor_mixed_pairing (lapse coefficient normalCorrection : SpatialPoint → ℝ)
    (mixed : LeafCovectorField) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) (index : Fin 2) :
    tensorPairing (collarTensor lapse coefficient normalCorrection mixed leaf point)
      (unitNormal lapse point) (spatialDirection index.succ) = mixed point index := by
  have hnormal : unitNormal lapse point 0 = (lapse point)⁻¹ := rfl
  have htangent (row : Fin 2) : unitNormal lapse point row.succ = 0 := rfl
  simp only [tensorPairing, Fin.sum_univ_succ, hnormal, htangent, mul_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero, collarTensor, blockTensor_zero_zero,
    blockTensor_zero_succ]
  simp only [spatialDirection, EuclideanSpace.single, PiLp.single_apply, (Fin.succ_ne_zero index).symm, if_false,
    Fin.succ_inj, mul_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  field_simp [hlapse]
  fin_cases index <;> norm_num [Fin.sum_univ_succ]

theorem leaf_inverse_trace (leaf : LeafMatrix) (hleaf : leaf.det ≠ 0)
    (hsymmetric : ∀ first second, leaf first second = leaf second first) :
    (∑ first, ∑ second, leaf⁻¹ first second * leaf first second) = 2 := by
  have htrace : (∑ first : Fin 2, ∑ second, leaf⁻¹ first second * leaf second first) = 2 := by
    have hmatrix := Matrix.nonsing_inv_mul leaf (isUnit_iff_ne_zero.mpr hleaf)
    have h00 := congrArg (fun matrix : LeafMatrix => matrix 0 0) hmatrix
    have h11 := congrArg (fun matrix : LeafMatrix => matrix 1 1) hmatrix
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h00 h11
    simpa +instances [Fin.sum_univ_succ, one_add_one_eq_two] using!
      congrArg₂ (fun first second : ℝ => first + second) h00 h11
  convert htrace using 1
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  rw [hsymmetric first second]

theorem collarTensor_trace (lapse coefficient normalCorrection : SpatialPoint → ℝ)
    (mixed : LeafCovectorField) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) (hleaf : (leaf point).det ≠ 0)
    (hsymmetric : ∀ first second, leaf point first second = leaf point second first) :
    tensorTrace (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point =
      3 * coefficient point + normalCorrection point / lapse point := by
  rw [tensorTrace, blockMetric_inverse lapse leaf point hlapse hleaf]
  have hmetric10 := hsymmetric 1 0
  simp only [blockInverse, collarTensor, Fin.sum_univ_succ,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero, blockTensor_succ_succ,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero]
  simp [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_apply, smul_eq_mul, hmetric10]
  field_simp [hlapse, hleaf] <;> simp only [Matrix.det_fin_two, hmetric10] <;> ring

theorem collarTensor_normSq (lapse coefficient normalCorrection : SpatialPoint → ℝ)
    (mixed : LeafCovectorField) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) (hleaf : (leaf point).det ≠ 0)
    (hsymmetric : ∀ first second, leaf point first second = leaf point second first) :
    tensorNormSq (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point =
      3 * coefficient point ^ 2 + 2 * coefficient point * (normalCorrection point / lapse point) +
        (normalCorrection point / lapse point) ^ 2 + 2 * leafCovectorNormSq leaf mixed point := by
  rw [tensorNormSq, blockMetric_inverse lapse leaf point hlapse hleaf]
  have hmetric10 := hsymmetric 1 0
  simp only [blockInverse, collarTensor, leafCovectorNormSq, Fin.sum_univ_succ,
    blockTensor_zero_zero, blockTensor_zero_succ, blockTensor_succ_zero, blockTensor_succ_succ,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero]
  simp [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_apply, smul_eq_mul, hmetric10]
  field_simp [hlapse, hleaf] <;> simp only [Matrix.det_fin_two, hmetric10] <;> ring

theorem collarTensor_energy_correction (lapse coefficient normalCorrection : SpatialPoint → ℝ)
    (mixed : LeafCovectorField) (leaf : LeafMetricField) (point : SpatialPoint)
    (hlapse : lapse point ≠ 0) (hleaf : (leaf point).det ≠ 0)
    (hsymmetric : ∀ first second, leaf point first second = leaf point second first) :
    energyDensity (blockMetric lapse leaf) (collarTensor lapse coefficient normalCorrection mixed leaf) point =
      coordinateScalarCurvature (blockMetric lapse leaf) point / 2 + 3 * coefficient point ^ 2 +
        2 * coefficient point * (normalCorrection point / lapse point) - leafCovectorNormSq leaf mixed point := by
  unfold energyDensity
  rw [collarTensor_trace lapse coefficient normalCorrection mixed leaf point hlapse hleaf hsymmetric,
    collarTensor_normSq lapse coefficient normalCorrection mixed leaf point hlapse hleaf hsymmetric]
  ring

end

end JSPPenrose.CollarCoordinates
