module
public import DirichletFaceGain
public import JSPPenrose.MetricAxialCordes

/-! Ellipticity and trace bounds for the positive half-ball comparison. -/
@[expose] public section
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace JSPPenrose.FlatDirichlet
open NormedSpace Filter Metric Set CompactFlatHessian Elliptic
open scoped BigOperators Topology RealInnerProductSpace Matrix.Norms.Elementwise
theorem matrix_operator_norm_le_of_frobenius
    (matrix : CovariantTensor) (bound : ℝ) (hbound : 0 ≤ bound)
    (hfrobenius : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      matrix row column ^ 2) ≤ bound ^ 2) :
    ‖Elliptic.matrixCLM matrix‖ ≤ bound := by
  apply ContinuousLinearMap.opNorm_le_bound _ hbound
  intro vector
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hbound (norm_nonneg vector))).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow]
  simp only [Elliptic.matrixCLM_apply]
  calc
    (∑ row : SpatialIndex, (∑ column : SpatialIndex, matrix row column * vector column) ^ 2) ≤
        ∑ row : SpatialIndex, (∑ column : SpatialIndex, matrix row column ^ 2) *
          (∑ column : SpatialIndex, vector column ^ 2) :=
      Finset.sum_le_sum fun row _ =>
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (matrix row) (fun column => vector column)
    _ = (∑ row : SpatialIndex, ∑ column : SpatialIndex, matrix row column ^ 2) * ‖vector‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_mul Finset.univ
        (fun row => ∑ column : SpatialIndex, matrix row column ^ 2)
        (∑ column : SpatialIndex, vector column ^ 2)).symm
    _ ≤ bound ^ 2 * ‖vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hfrobenius (sq_nonneg _)

theorem matrix_entry_abs_le_operator_norm (matrix : CovariantTensor) (row column : SpatialIndex) :
    |matrix row column| ≤ ‖Elliptic.matrixCLM matrix‖ := by
  have hentry : Elliptic.matrixCLM matrix (EuclideanSpace.single column 1) row =
      matrix row column := by
    change (Matrix.mulVec matrix (Pi.single column 1)) row = matrix row column
    simp only [Matrix.mulVec_single_one, Matrix.col_apply]
  calc
    |matrix row column| = ‖Elliptic.matrixCLM matrix (EuclideanSpace.single column 1) row‖ := by
      rw [hentry, Real.norm_eq_abs]
    _ ≤ ‖Elliptic.matrixCLM matrix (EuclideanSpace.single column 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖Elliptic.matrixCLM matrix‖ * ‖EuclideanSpace.single column (1 : ℝ)‖ :=
      (Elliptic.matrixCLM matrix).le_opNorm _
    _ = ‖Elliptic.matrixCLM matrix‖ := by
      simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

theorem matrix_bounds_of_frobenius_defect
    (matrix : CovariantTensor) (defect : ℝ) (hdefect : 0 ≤ defect) (hdefectSmall : defect < 1)
    (hfrobenius : (∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (matrix row column - (1 : CovariantTensor) row column) ^ 2) ≤ defect ^ 2) :
    (∀ vector : SpatialPoint, (1 - defect) * ‖vector‖ ^ 2 ≤
      inner ℝ (Elliptic.matrixCLM matrix vector) vector) ∧
      ‖Elliptic.matrixCLM matrix‖ ≤ 2 ∧
      (∀ row column, |matrix row column| ≤ 2) := by
  have herror : ‖Elliptic.matrixCLM matrix - 1‖ ≤ defect := by
    have h := matrix_operator_norm_le_of_frobenius (matrix - 1) defect hdefect
      (by simpa only [Matrix.sub_apply] using hfrobenius)
    simpa only [Elliptic.matrixCLM, map_sub, map_one] using h
  have hnorm : ‖Elliptic.matrixCLM matrix‖ ≤ 2 := calc
    ‖Elliptic.matrixCLM matrix‖ = ‖(Elliptic.matrixCLM matrix - 1) + 1‖ := by
      rw [sub_add_cancel]
    _ ≤ ‖Elliptic.matrixCLM matrix - 1‖ + ‖(1 : SpatialPoint →L[ℝ] SpatialPoint)‖ := norm_add_le _ _
    _ ≤ defect + 1 := add_le_add herror ContinuousLinearMap.norm_id_le
    _ ≤ 2 := by linarith
  refine ⟨?_, hnorm, fun row column => (matrix_entry_abs_le_operator_norm matrix row column).trans hnorm⟩
  intro vector
  have hquadratic : |inner ℝ ((Elliptic.matrixCLM matrix - 1) vector) vector| ≤
      defect * ‖vector‖ ^ 2 := calc
    _ ≤ ‖(Elliptic.matrixCLM matrix - 1) vector‖ * ‖vector‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖Elliptic.matrixCLM matrix - 1‖ * ‖vector‖) * ‖vector‖ :=
      mul_le_mul_of_nonneg_right ((Elliptic.matrixCLM matrix - 1).le_opNorm vector) (norm_nonneg _)
    _ = ‖Elliptic.matrixCLM matrix - 1‖ * ‖vector‖ ^ 2 := by ring
    _ ≤ defect * ‖vector‖ ^ 2 := mul_le_mul_of_nonneg_right herror (sq_nonneg _)
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left,
    real_inner_self_eq_norm_sq] at hquadratic
  nlinarith only [(abs_le.mp hquadratic).1]

theorem metricAxialPrincipal_isSymmetric
    (inverseMetric : CovariantTensor) (hmetric : inverseMetric.IsHermitian)
    (coefficient : ℝ) (covector : SpatialPoint) :
    (Elliptic.matrixCLM (metricAxialPrincipal inverseMetric coefficient covector) :
      SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
  apply Matrix.isSymmetric_toEuclideanLin_iff.mpr
  apply Matrix.IsHermitian.ext
  intro row column
  have hentry : inverseMetric column row = inverseMetric row column := by
    simpa only [star_trivial] using hmetric.apply row column
  change inverseMetric column row -
      ((1 - coefficient) / inner ℝ (Elliptic.matrixCLM inverseMetric covector) covector) *
        (Elliptic.matrixCLM inverseMetric covector column * Elliptic.matrixCLM inverseMetric covector row) =
    inverseMetric row column -
      ((1 - coefficient) / inner ℝ (Elliptic.matrixCLM inverseMetric covector) covector) *
        (Elliptic.matrixCLM inverseMetric covector row * Elliptic.matrixCLM inverseMetric covector column)
  rw [hentry, mul_comm (Elliptic.matrixCLM inverseMetric covector column)]

theorem ellipticity_and_trace_of_cordes {U : Set SpatialPoint} (A : TensorField)
    {d : ℝ} (hd : 0 ≤ d) (hd1 : d < 1)
    (hs : ∀ x ∈ U, (matrixCLM (A x) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hdef : ∀ x ∈ U, (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (A x i j - (1 : CovariantTensor) i j)^2) ≤ d^2) :
    IsUniformlyElliptic (fun x => matrixCLM (A x)) U (1-d) ∧
    (∀ x ∈ U, LinearMap.trace ℝ SpatialPoint (matrixCLM (A x) : SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ 6) := by
  have hb (x : SpatialPoint) (hx : x ∈ U) := matrix_bounds_of_frobenius_defect
    (A x) d hd hd1 (hdef x hx)
  refine ⟨⟨by linarith,hs,fun x hx => (hb x hx).1⟩,?_⟩
  intro x hx
  let v := EuclideanSpace.basisFun SpatialIndex ℝ
  rw [LinearMap.trace_eq_sum_inner _ v]
  calc
    _ ≤ ∑ _i : SpatialIndex, (2:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hunit : ‖v i‖=1 := v.norm_eq_one i
      have h1 := (le_abs_self _).trans (abs_real_inner_le_norm (v i) (matrixCLM (A x) (v i)))
      have h2 := (matrixCLM (A x)).le_opNorm (v i)
      rw [hunit,one_mul] at h1
      rw [hunit,mul_one] at h2
      exact h1.trans (h2.trans (hb x hx).2.1)
    _ = _ := by norm_num [Fin.sum_univ_three]

end JSPPenrose.FlatDirichlet
#print axioms JSPPenrose.FlatDirichlet.ellipticity_and_trace_of_cordes
#print axioms JSPPenrose.FlatDirichlet.metricAxialPrincipal_isSymmetric
