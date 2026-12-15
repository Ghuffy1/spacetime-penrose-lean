module

public import JSPPenrose.RotatedHessianContraction
public import JSPPenrose.FiniteCoordinateMetricRegularity
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Group.Bounded

/-!
Uniform rotated coordinate bounds from the actual metric and prescribed
field on a compact convex set, with the connection contribution retained.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EuclideanContactAlignment

noncomputable section

open Matrix Set
open scoped BigOperators ContDiff Topology RealInnerProductSpace Matrix.Norms.Elementwise

def connectionSize (base : TensorField) (point : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, ∑ column : SpatialIndex, ∑ upper : SpatialIndex,
    |coordinateChristoffel base point upper row column|

private theorem norm_sq_toLp (vector : CartesianPoint) :
    ‖(WithLp.toLp 2 vector : SpatialPoint)‖ ^ 2 = vector ⬝ᵥ vector := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp] using
    (real_inner_self_eq_norm_sq (WithLp.toLp 2 vector : SpatialPoint)).symm

private theorem rotationMatrix_entry_bound (rotation : Rotation) (row column : SpatialIndex) :
    |rotationMatrix rotation row column| ≤ 1 := by
  have h := PiLp.norm_apply_le (rotation (spatialDirection column)) row
  change |rotation (spatialDirection column) row| ≤ 1
  simpa only [rotationMatrix, BoundaryShear.derivativeMatrix_apply, Real.norm_eq_abs,
    rotation.norm_map, spatialDirection, EuclideanSpace.single, PiLp.norm_single, norm_one] using h

theorem rotation_conjugate_norm_le (rotation : Rotation) (matrix : CovariantTensor) :
    ‖rotationMatrix rotation * matrix * rotationMatrix rotation.symm‖ ≤ 9 * ‖matrix‖ := by
  apply (Matrix.norm_le_iff (mul_nonneg (by norm_num) (norm_nonneg _))).mpr
  intro row column
  rw [Real.norm_eq_abs]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  calc
    _ ≤ ∑ first : SpatialIndex, |∑ second : SpatialIndex,
        rotationMatrix rotation row second * matrix second first *
          rotationMatrix rotation.symm first column| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ first : SpatialIndex, ∑ second : SpatialIndex,
        |rotationMatrix rotation row second * matrix second first *
          rotationMatrix rotation.symm first column| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _first : SpatialIndex, ∑ _second : SpatialIndex, ‖matrix‖ := by
      apply Finset.sum_le_sum
      intro first _
      apply Finset.sum_le_sum
      intro second _
      rw [abs_mul, abs_mul]
      calc
        _ ≤ 1 * ‖matrix‖ * 1 :=
          mul_le_mul (mul_le_mul (rotationMatrix_entry_bound rotation row second)
            (by simpa only [Real.norm_eq_abs] using
              (Matrix.norm_apply_le_norm matrix (i := second) (j := first)))
            (abs_nonneg _) (by norm_num))
            (rotationMatrix_entry_bound rotation.symm first column) (abs_nonneg _)
            (mul_nonneg (by norm_num) (norm_nonneg _))
        _ = _ := by ring
    _ = _ := by norm_num [SpatialIndex, Fin.sum_univ_succ] <;> ring

private theorem matrixCLM_conjugate (rotation : Rotation) (matrix : CovariantTensor)
    (vector : SpatialPoint) :
    Elliptic.matrixCLM (rotationMatrix rotation * matrix * rotationMatrix rotation.symm) vector =
      rotation (Elliptic.matrixCLM matrix (rotation.symm vector)) := by
  change WithLp.toLp 2
    ((rotationMatrix rotation * matrix * rotationMatrix rotation.symm) *ᵥ WithLp.ofLp vector) = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rotationMatrix_mulVec,
    rotationMatrix_mulVec]
  rfl

private theorem quadratic_conjugate (rotation : Rotation) (matrix : CovariantTensor)
    (vector : SpatialPoint) :
    inner ℝ vector
      (Elliptic.matrixCLM (rotationMatrix rotation * matrix * rotationMatrix rotation.symm) vector) =
        inner ℝ (rotation.symm vector) (Elliptic.matrixCLM matrix (rotation.symm vector)) := by
  rw [matrixCLM_conjugate]
  simpa only [rotation.apply_symm_apply] using
    rotation.inner_map_map (rotation.symm vector)
      (Elliptic.matrixCLM matrix (rotation.symm vector))

theorem inverse_rotated_at (rotation : Rotation) (base : TensorField) {point : SpatialPoint}
    (hpositive : (base point).PosDef) :
    (rotatedMetric rotation base (rotation point))⁻¹ =
      rotationMatrix rotation * (base point)⁻¹ * rotationMatrix rotation.symm := by
  simpa only [rotation.symm_apply_apply] using
    rotatedMetric_inverse rotation base (point := rotation point)
      (by simpa only [rotation.symm_apply_apply] using hpositive)

theorem connectionCoefficientSize_le (matrix : CovariantTensor) (base : TensorField)
    (point : SpatialPoint) (bound : ℝ)
    (hentry : ∀ row column, |matrix row column| ≤ bound) :
    connectionCoefficientSize matrix base point ≤ bound * connectionSize base point := by
  unfold connectionCoefficientSize connectionSize
  simp only [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro row _
  apply Finset.sum_le_sum
  intro column _
  exact Finset.sum_le_sum fun upper _ =>
    mul_le_mul_of_nonneg_right (hentry row column) (abs_nonneg _)

theorem exists_compact_rotated_bounds (base : TensorField) (prescribed : SpatialPoint → ℝ)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hconvex : Convex ℝ region)
    (hnonempty : region.Nonempty)
    (hbase : ∀ point ∈ region, ContDiffAt ℝ 1 base point)
    (hprescribed : ∀ point ∈ region, ContDiffAt ℝ 1 prescribed point)
    (hpositive : ∀ point ∈ region, (base point).PosDef) :
    ∃ lower upper variation connection : ℝ,
      0 < lower ∧ 0 < upper ∧ 0 ≤ variation ∧ 0 ≤ connection ∧
      (∀ (rotation : Rotation) point, point ∈ region →
        ((rotatedMetric rotation base (rotation point))⁻¹).IsHermitian ∧
        ∀ vector : CartesianPoint,
          lower * (vector ⬝ᵥ vector) ≤ vector ⬝ᵥ
            ((rotatedMetric rotation base (rotation point))⁻¹ *ᵥ vector) ∧
          vector ⬝ᵥ ((rotatedMetric rotation base (rotation point))⁻¹ *ᵥ vector) ≤
            upper * (vector ⬝ᵥ vector)) ∧
      (∀ (rotation : Rotation) first, first ∈ region → ∀ second, second ∈ region →
        ‖(rotatedMetric rotation base (rotation first))⁻¹ -
            (rotatedMetric rotation base (rotation second))⁻¹‖ +
          |rotatedScalar rotation prescribed (rotation first) -
            rotatedScalar rotation prescribed (rotation second)| ≤
          variation * ‖rotation first - rotation second‖) ∧
      (∀ point ∈ region, connectionSize base point ≤ connection) := by
  have hinverseAt (point : SpatialPoint) (hpoint : point ∈ region) :
      ContDiffAt ℝ 1 (fun other => (base other)⁻¹) point :=
    contDiffAt_tensor_inverse_order 1 (hbase point hpoint) (hpositive point hpoint).det_pos.ne'
  have hinverse : ContDiffOn ℝ 1 (fun other => (base other)⁻¹) region :=
    fun point hpoint => (hinverseAt point hpoint).contDiffWithinAt
  have hvalue : ContDiffOn ℝ 1 prescribed region :=
    fun point hpoint => (hprescribed point hpoint).contDiffWithinAt
  obtain ⟨metricLipschitz, hmetricLipschitz⟩ :=
    hinverse.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  obtain ⟨valueLipschitz, hvalueLipschitz⟩ :=
    hvalue.exists_lipschitzOnWith one_ne_zero hconvex hcompact
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor →
      SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hoperator : ContinuousOn (coordinatePrincipal base) region :=
    hlinear.comp_continuousOn hinverse.continuousOn
  obtain ⟨lower, hlower, hcoercive⟩ :=
    Elliptic.exists_uniformlyElliptic_on_compact (coordinatePrincipal base) region
      hcompact hnonempty hoperator
      (fun point hpoint => coordinatePrincipal_symmetric (hpositive point hpoint))
      (fun point hpoint vector hvector =>
        coordinatePrincipal_positive (hpositive point hpoint) vector hvector)
  obtain ⟨operatorBound, hoperatorBound⟩ := hcompact.exists_bound_of_continuousOn hoperator
  have hconnection : ContinuousOn (connectionSize base) region := by
    unfold connectionSize
    apply continuousOn_finsetSum Finset.univ
    intro row _
    apply continuousOn_finsetSum Finset.univ
    intro column _
    apply continuousOn_finsetSum Finset.univ
    intro upper _
    intro point hpoint
    exact (contDiffAt_coordinateChristoffel_order 0 (hbase point hpoint)
      (hpositive point hpoint).det_pos.ne' upper row column).continuousAt.abs.continuousWithinAt
  obtain ⟨connectionBound, hconnectionBound⟩ :=
    hcompact.exists_bound_of_continuousOn hconnection
  let upper : ℝ := |operatorBound| + 1
  let variation : ℝ := 9 * metricLipschitz + valueLipschitz
  let connection : ℝ := |connectionBound| + 1
  refine ⟨lower, upper, variation, connection, hlower, by dsimp [upper]; positivity,
    by dsimp [variation]; positivity, by dsimp [connection]; positivity, ?_, ?_, ?_⟩
  · intro rotation point hpoint
    have hmetric : (rotatedMetric rotation base (rotation point)).PosDef :=
      rotatedMetric_positive rotation base
        (by simpa only [rotation.symm_apply_apply] using hpositive point hpoint)
    refine ⟨(Matrix.posDef_inv_iff.mpr hmetric).isHermitian, ?_⟩
    intro vector
    let euclidean : SpatialPoint := WithLp.toLp 2 vector
    have hquadratic : vector ⬝ᵥ
        ((rotatedMetric rotation base (rotation point))⁻¹ *ᵥ vector) =
        inner ℝ (rotation.symm euclidean)
          (coordinatePrincipal base point (rotation.symm euclidean)) := by
      have hinner := Matrix.inner_toEuclideanCLM
        ((rotatedMetric rotation base (rotation point))⁻¹) euclidean euclidean
      rw [inverse_rotated_at rotation base (hpositive point hpoint)] at hinner ⊢
      exact hinner.symm.trans (quadratic_conjugate rotation _ euclidean)
    have hnorm : ‖rotation.symm euclidean‖ ^ 2 = vector ⬝ᵥ vector := by
      rw [rotation.symm.norm_map]
      exact norm_sq_toLp vector
    rw [hquadratic]
    constructor
    · have h := hcoercive.coercive point hpoint (rotation.symm euclidean)
      rw [real_inner_comm, hnorm] at h
      exact h
    · calc
        _ ≤ ‖rotation.symm euclidean‖ *
            ‖coordinatePrincipal base point (rotation.symm euclidean)‖ := real_inner_le_norm _ _
        _ ≤ ‖rotation.symm euclidean‖ *
            (‖coordinatePrincipal base point‖ * ‖rotation.symm euclidean‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖rotation.symm euclidean‖ * (upper * ‖rotation.symm euclidean‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (hoperatorBound point hpoint).trans
            ((le_abs_self operatorBound).trans (le_add_of_nonneg_right zero_le_one))
        _ = upper * (vector ⬝ᵥ vector) := by rw [← hnorm]; ring
  · intro rotation first hfirst second hsecond
    rw [inverse_rotated_at rotation base (hpositive first hfirst),
      inverse_rotated_at rotation base (hpositive second hsecond)]
    have hmatrix : ‖(base first)⁻¹ - (base second)⁻¹‖ ≤
        (metricLipschitz : ℝ) * ‖first - second‖ := by
      simpa only [dist_eq_norm] using hmetricLipschitz.dist_le_mul first hfirst second hsecond
    have hscalar : |prescribed first - prescribed second| ≤
        (valueLipschitz : ℝ) * ‖first - second‖ := by
      simpa only [dist_eq_norm,Real.norm_eq_abs] using hvalueLipschitz.dist_le_mul first hfirst second hsecond
    calc
      _ = ‖rotationMatrix rotation * ((base first)⁻¹ - (base second)⁻¹) *
          rotationMatrix rotation.symm‖ + |prescribed first - prescribed second| := by
        simp only [mul_sub, sub_mul, rotatedScalar, Function.comp_apply,
          rotation.symm_apply_apply]
      _ ≤ 9 * ‖(base first)⁻¹ - (base second)⁻¹‖ + |prescribed first - prescribed second| :=
        add_le_add (rotation_conjugate_norm_le rotation _) le_rfl
      _ ≤ 9 * ((metricLipschitz : ℝ) * ‖first - second‖) +
          (valueLipschitz : ℝ) * ‖first - second‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hmatrix (by norm_num)) hscalar
      _ = variation * ‖rotation first - rotation second‖ := by
        rw [← rotation.map_sub, rotation.norm_map]
        dsimp only [variation]
        ring
  · intro point hpoint
    have bound : |connectionSize base point| ≤ connectionBound := by
      simpa only [Real.norm_eq_abs] using hconnectionBound point hpoint
    exact (le_abs_self (connectionSize base point)).trans
      (bound.trans
        ((le_abs_self connectionBound).trans (le_add_of_nonneg_right zero_le_one)))

theorem rotated_source_bound_of_covariant_equation
    (rotation : Rotation) (base : TensorField) (scalar : SpatialPoint → ℝ)
    (matrix : CovariantTensor) {point : SpatialPoint}
    (hscalar : ContDiffAt ℝ 2 scalar point) (source sourceBound entryBound connectionBound : ℝ)
    (hsourceBound : 0 ≤ sourceBound) (hentryBound : 0 ≤ entryBound)
    (hconnectionBound : 0 ≤ connectionBound)
    (hequation : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      matrix row column * coordinateHessian base scalar point row column) = source)
    (hsource : |source| ≤ sourceBound * (1 + ‖gradient scalar point‖))
    (hentry : ∀ row column, |matrix row column| ≤ entryBound)
    (hconnection : connectionSize base point ≤ connectionBound) :
    |AxialSchur.coordinateContraction
      (rotationMatrix rotation * matrix * rotationMatrix rotation.symm)
      (fderiv ℝ (fderiv ℝ (rotatedScalar rotation scalar)) (rotation point))| ≤
      (sourceBound + entryBound * connectionBound) * (1 + ‖gradient scalar point‖) := by
  have hpoint : ContDiffAt ℝ 2 scalar (rotation.symm (rotation point)) := by
    simpa only [rotation.symm_apply_apply] using hscalar
  rw [hessianContraction_rotatedScalar rotation matrix scalar hpoint,
    rotation.symm_apply_apply, euclideanContraction_eq_covariant_add_remainder matrix base scalar hscalar,
    hequation]
  have hcoefficient : connectionCoefficientSize matrix base point ≤ entryBound * connectionBound :=
    (connectionCoefficientSize_le matrix base point entryBound hentry).trans
      (mul_le_mul_of_nonneg_left hconnection hentryBound)
  have hremainder := (connectionRemainder_bound matrix base scalar point).trans
    (mul_le_mul_of_nonneg_right hcoefficient (norm_nonneg _))
  have hsum := (abs_add_le source (connectionRemainder matrix base scalar point)).trans
    (add_le_add hsource hremainder)
  exact hsum.trans (by nlinarith [mul_nonneg hentryBound hconnectionBound])

end

end JSPPenrose.EuclideanContactAlignment
