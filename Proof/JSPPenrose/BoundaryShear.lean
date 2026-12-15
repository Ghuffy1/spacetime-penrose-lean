module

public import JSPPenrose.NeumannReflection
public import JSPPenrose.LocalSmoothInverse
public import JSPPenrose.BoundaryCoordinateMetric
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Tactic.NoncommRing

/-!
An explicit boundary-preserving shear removes mixed normal-tangential
entries of a contravariant metric at the flat interface. The matrix
calculation and the local coordinate map are independent of PDE estimates.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Matrix Set
open scoped BigOperators Topology ContDiff

namespace JSPPenrose.BoundaryShear

variable {dimension : ℕ}

abbrev CoordinateSpace (dimension : ℕ) := EuclideanSpace ℝ (Fin dimension)
abbrev CoordinateMatrix (dimension : ℕ) := Matrix (Fin dimension) (Fin dimension) ℝ

def shearRankOne (normal : Fin dimension) (coefficient : Fin dimension → ℝ) :
    CoordinateMatrix dimension :=
  Matrix.vecMulVec coefficient (Pi.single normal 1)

def shearJacobian (normal : Fin dimension) (coefficient : Fin dimension → ℝ) :
    CoordinateMatrix dimension :=
  1 + shearRankOne normal coefficient

def inverseShearJacobian (normal : Fin dimension) (coefficient : Fin dimension → ℝ) :
    CoordinateMatrix dimension :=
  1 - shearRankOne normal coefficient

theorem shearRankOne_sq_zero (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (hnormal : coefficient normal = 0) :
    shearRankOne normal coefficient * shearRankOne normal coefficient = 0 := by
  simp [shearRankOne, Matrix.vecMulVec_mul_vecMulVec, hnormal]

theorem inverseShearJacobian_mul (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (hnormal : coefficient normal = 0) :
    inverseShearJacobian normal coefficient * shearJacobian normal coefficient = 1 := by
  have hnilpotent := shearRankOne_sq_zero normal coefficient hnormal
  dsimp only [inverseShearJacobian, shearJacobian]
  noncomm_ring [hnilpotent]

theorem shearJacobian_mul_inverse (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (hnormal : coefficient normal = 0) :
    shearJacobian normal coefficient * inverseShearJacobian normal coefficient = 1 := by
  have hnilpotent := shearRankOne_sq_zero normal coefficient hnormal
  dsimp only [inverseShearJacobian, shearJacobian]
  noncomm_ring [hnilpotent]

theorem shearJacobian_inv (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (hnormal : coefficient normal = 0) :
    (shearJacobian normal coefficient)⁻¹ = inverseShearJacobian normal coefficient :=
  Matrix.inv_eq_left_inv (inverseShearJacobian_mul normal coefficient hnormal)

def transformedInverse (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (matrix : CoordinateMatrix dimension) : CoordinateMatrix dimension :=
  inverseShearJacobian normal coefficient * matrix *
    (inverseShearJacobian normal coefficient)ᵀ

theorem transformedInverse_apply (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (matrix : CoordinateMatrix dimension) (row column : Fin dimension) :
    transformedInverse normal coefficient matrix row column =
      matrix row column - coefficient row * matrix normal column -
        matrix row normal * coefficient column +
          coefficient row * matrix normal normal * coefficient column := by
  let rankOne := shearRankOne normal coefficient
  have hleft : (rankOne * matrix) row column = coefficient row * matrix normal column := by
    simp [rankOne, shearRankOne, Matrix.vecMulVec_mul, Matrix.vecMulVec_apply]
  have hright : (matrix * rankOneᵀ) row column = matrix row normal * coefficient column := by
    simp [rankOne, shearRankOne, Matrix.transpose_vecMulVec,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_apply]
  have hcross : (rankOne * matrix * rankOneᵀ) row column =
      coefficient row * matrix normal normal * coefficient column := by
    simp [rankOne, shearRankOne, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.vecMul_vecMulVec, Matrix.vecMulVec_apply, mul_assoc]
  have hexpand : (1 - rankOne) * matrix * (1 - rankOneᵀ) =
      matrix - rankOne * matrix - matrix * rankOneᵀ + rankOne * matrix * rankOneᵀ := by
    noncomm_ring
  change (((1 - rankOne) * matrix * (1 - rankOne)ᵀ : CoordinateMatrix dimension)) row column = _
  rw [Matrix.transpose_sub, Matrix.transpose_one, hexpand]
  simp only [Matrix.add_apply, Matrix.sub_apply, hleft, hright, hcross]

def orthogonalizingCoefficient (normal : Fin dimension) (matrix : CoordinateMatrix dimension)
    (index : Fin dimension) : ℝ :=
  if index = normal then 0 else matrix index normal / matrix normal normal

theorem orthogonalizingCoefficient_normal (normal : Fin dimension)
    (matrix : CoordinateMatrix dimension) :
    orthogonalizingCoefficient normal matrix normal = 0 := by
  simp [orthogonalizingCoefficient]

theorem transformedInverse_normal_column (normal : Fin dimension)
    (matrix : CoordinateMatrix dimension) (hpositive : 0 < matrix normal normal)
    (row : Fin dimension) (hrow : row ≠ normal) :
    transformedInverse normal (orthogonalizingCoefficient normal matrix) matrix row normal = 0 := by
  rw [transformedInverse_apply, orthogonalizingCoefficient_normal]
  simp only [orthogonalizingCoefficient, ite_eq_right hrow, mul_zero, sub_zero, add_zero]
  field_simp [hpositive.ne']
  ring

theorem transformedInverse_normal_row (normal : Fin dimension)
    (matrix : CoordinateMatrix dimension) (hsymmetric : matrix.IsSymm)
    (hpositive : 0 < matrix normal normal) (column : Fin dimension) (hcolumn : column ≠ normal) :
    transformedInverse normal (orthogonalizingCoefficient normal matrix) matrix normal column = 0 := by
  rw [transformedInverse_apply, orthogonalizingCoefficient_normal]
  simp only [orthogonalizingCoefficient, ite_eq_right hcolumn, zero_mul, sub_zero, add_zero]
  rw [← hsymmetric.apply normal column]
  field_simp [hpositive.ne']
  ring

theorem transformedInverse_normal_normal (normal : Fin dimension)
    (matrix : CoordinateMatrix dimension) :
    transformedInverse normal (orthogonalizingCoefficient normal matrix) matrix normal normal =
      matrix normal normal := by
  rw [transformedInverse_apply, orthogonalizingCoefficient_normal]
  ring

theorem transformedInverse_mixed_zero_of_posDef (normal : Fin dimension)
    (matrix : CoordinateMatrix dimension) (hpositive : matrix.PosDef) :
    (∀ row, row ≠ normal →
      transformedInverse normal (orthogonalizingCoefficient normal matrix) matrix row normal = 0) ∧
    (∀ column, column ≠ normal →
      transformedInverse normal (orthogonalizingCoefficient normal matrix) matrix normal column = 0) := by
  constructor
  · exact fun row hrow => transformedInverse_normal_column normal matrix hpositive.diag_pos row hrow
  · exact fun column hcolumn => transformedInverse_normal_row normal matrix
      hpositive.isHermitian.isSymm hpositive.diag_pos column hcolumn

theorem pulledBackMetric_inverse (normal : Fin dimension) (coefficient : Fin dimension → ℝ)
    (hnormal : coefficient normal = 0) (metric : CoordinateMatrix dimension) :
    ((shearJacobian normal coefficient)ᵀ * metric * shearJacobian normal coefficient)⁻¹ =
      transformedInverse normal coefficient metric⁻¹ := by
  simp only [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
    shearJacobian_inv normal coefficient hnormal, transformedInverse, Matrix.mul_assoc]

theorem pulledBackMetric_inverse_mixed_zero (normal : Fin dimension)
    (metric : CoordinateMatrix dimension) (hmetric : metric.PosDef) :
    let coefficient := orthogonalizingCoefficient normal metric⁻¹
    (∀ row, row ≠ normal →
      ((shearJacobian normal coefficient)ᵀ * metric * shearJacobian normal coefficient)⁻¹
        row normal = 0) ∧
    (∀ column, column ≠ normal →
      ((shearJacobian normal coefficient)ᵀ * metric * shearJacobian normal coefficient)⁻¹
        normal column = 0) := by
  dsimp only
  rw [pulledBackMetric_inverse normal _ (orthogonalizingCoefficient_normal normal metric⁻¹)]
  exact transformedInverse_mixed_zero_of_posDef normal metric⁻¹ hmetric.inv

def shearMap (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (point : CoordinateSpace dimension) : CoordinateSpace dimension :=
  point + point normal • coefficient point

theorem shearMap_normal (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (hnormal : ∀ point, coefficient point normal = 0) (point : CoordinateSpace dimension) :
    shearMap normal coefficient point normal = point normal := by
  simp [shearMap, hnormal]

theorem shearMap_fix_interface (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension → CoordinateSpace dimension)
    (point : CoordinateSpace dimension) (hpoint : point normal = 0) :
    shearMap normal coefficient point = point := by
  simp [shearMap, hpoint]

theorem shearMap_contDiff (normal : Fin dimension)
    {coefficient : CoordinateSpace dimension → CoordinateSpace dimension}
    (hcoefficient : ContDiff ℝ ∞ coefficient) :
    ContDiff ℝ ∞ (shearMap normal coefficient) :=
  contDiff_id.add ((EuclideanSpace.proj normal).contDiff.smul hcoefficient)

theorem shearMap_contDiffAt (normal : Fin dimension)
    {coefficient : CoordinateSpace dimension → CoordinateSpace dimension}
    {point : CoordinateSpace dimension} (hcoefficient : ContDiffAt ℝ ∞ coefficient point) :
    ContDiffAt ℝ ∞ (shearMap normal coefficient) point :=
  contDiffAt_id.add ((EuclideanSpace.proj normal).contDiff.contDiffAt.smul hcoefficient)

theorem normalProjection_contDiff (normal : Fin dimension) :
    ContDiff ℝ ∞ (NeumannReflection.normalProjection normal) := by
  have hprojection : NeumannReflection.normalProjection normal =
      fun point => point - point normal • EuclideanSpace.single normal (1 : ℝ) := by
    funext point
    ext index
    simp [NeumannReflection.normalProjection, PiLp.single_apply]
  rw [hprojection]
  have hheight : ContDiff ℝ ∞ (fun point : CoordinateSpace dimension => point normal) :=
    contDiff_piLp_apply 2
  exact contDiff_id.sub (hheight.smul_const (EuclideanSpace.single normal (1 : ℝ)))

theorem normalProjection_fix (normal : Fin dimension)
    {point : CoordinateSpace dimension} (hpoint : point normal = 0) :
    NeumannReflection.normalProjection normal point = point := by
  simp [NeumannReflection.normalProjection, hpoint]

theorem boundaryTrace_contDiffAt_of_projection (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} {region : Set (CoordinateSpace dimension)}
    {point : CoordinateSpace dimension}
    (hregion : region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}]
      (NeumannReflection.normalProjection normal point))
    (hfunction : ContDiffWithinAt ℝ ∞ function region
      (NeumannReflection.normalProjection normal point)) :
    ContDiffAt ℝ ∞ (fun other => function (NeumannReflection.normalProjection normal other)) point := by
  have hprojection := (normalProjection_contDiff normal).contDiffAt (x := point)
  have hmaps : MapsTo (NeumannReflection.normalProjection normal) univ
      {other : CoordinateSpace dimension | 0 ≤ other normal} := by
    intro other _
    change 0 ≤ NeumannReflection.normalProjection normal other normal
    rw [NeumannReflection.normalProjection_apply_normal]
  have htendsto := hprojection.continuousAt.continuousWithinAt.tendsto_nhdsWithin hmaps
  have hpreimage : NeumannReflection.normalProjection normal ⁻¹' region ∈ 𝓝[univ] point :=
    htendsto hregion
  have hcomposed := hfunction.comp_of_preimage_mem_nhdsWithin point
    hprojection.contDiffWithinAt hpreimage
  exact hcomposed.contDiffAt (by simp)

theorem boundaryTrace_contDiffAt (normal : Fin dimension)
    {function : CoordinateSpace dimension → ℝ} {region : Set (CoordinateSpace dimension)}
    {point : CoordinateSpace dimension} (hpoint : point normal = 0)
    (hregion : region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}] point)
    (hfunction : ContDiffWithinAt ℝ ∞ function region point) :
    ContDiffAt ℝ ∞ (fun other => function (NeumannReflection.normalProjection normal other)) point := by
  apply boundaryTrace_contDiffAt_of_projection normal
  · simpa only [normalProjection_fix normal hpoint] using hregion
  · simpa only [normalProjection_fix normal hpoint] using hfunction

theorem normalProjection_preimage_open (normal : Fin dimension)
    {region : Set (CoordinateSpace dimension)}
    (hregion : ∀ point ∈ region,
      region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}] point) :
    IsOpen (NeumannReflection.normalProjection normal ⁻¹' region) := by
  apply isOpen_iff_mem_nhds.mpr
  intro point hpoint
  have hmaps : MapsTo (NeumannReflection.normalProjection normal) univ
      {other : CoordinateSpace dimension | 0 ≤ other normal} := by
    intro other _
    change 0 ≤ NeumannReflection.normalProjection normal other normal
    rw [NeumannReflection.normalProjection_apply_normal]
  have hcontinuous : ContinuousWithinAt (NeumannReflection.normalProjection normal) univ point :=
    (normalProjection_contDiff normal).continuous.continuousAt.continuousWithinAt
  have htendsto := hcontinuous.tendsto_nhdsWithin hmaps
  have hpreimage : NeumannReflection.normalProjection normal ⁻¹' region ∈ 𝓝[univ] point :=
    htendsto (hregion _ hpoint)
  simpa only [nhdsWithin_univ] using hpreimage

def boundaryCoefficient (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension) : CoordinateSpace dimension :=
  WithLp.toLp 2 (orthogonalizingCoefficient normal
    (matrix (NeumannReflection.normalProjection normal point)))

theorem boundaryCoefficient_normal (normal : Fin dimension)
    (matrix : CoordinateSpace dimension → CoordinateMatrix dimension)
    (point : CoordinateSpace dimension) : boundaryCoefficient normal matrix point normal = 0 := by
  exact orthogonalizingCoefficient_normal _ _

theorem boundaryCoefficient_contDiffAt_of_projection (normal : Fin dimension)
    {matrix : CoordinateSpace dimension → CoordinateMatrix dimension}
    {region : Set (CoordinateSpace dimension)} {point : CoordinateSpace dimension}
    (hregion : region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}]
      (NeumannReflection.normalProjection normal point))
    (hmatrix : ∀ row column, ContDiffWithinAt ℝ ∞ (fun other => matrix other row column) region
      (NeumannReflection.normalProjection normal point))
    (hpositive : 0 < matrix (NeumannReflection.normalProjection normal point) normal normal) :
    ContDiffAt ℝ ∞ (boundaryCoefficient normal matrix) point := by
  apply (contDiffAt_piLp 2).2
  intro index
  by_cases hindex : index = normal
  · simpa only [boundaryCoefficient, PiLp.toLp_apply, orthogonalizingCoefficient,
      ite_eq_left hindex] using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : CoordinateSpace dimension => (0 : ℝ)) point)
  · have hnumerator := boundaryTrace_contDiffAt_of_projection normal hregion (hmatrix index normal)
    have hdenominator := boundaryTrace_contDiffAt_of_projection normal hregion (hmatrix normal normal)
    have hnonzero : matrix (NeumannReflection.normalProjection normal point) normal normal ≠ 0 := by
      exact hpositive.ne'
    simp only [boundaryCoefficient, PiLp.toLp_apply, orthogonalizingCoefficient,
      ite_eq_right hindex]
    convert hnumerator.div hdenominator hnonzero using 1

theorem boundaryCoefficient_contDiffAt (normal : Fin dimension)
    {matrix : CoordinateSpace dimension → CoordinateMatrix dimension}
    {region : Set (CoordinateSpace dimension)} {point : CoordinateSpace dimension}
    (hpoint : point normal = 0)
    (hregion : region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}] point)
    (hmatrix : ∀ row column, ContDiffWithinAt ℝ ∞ (fun other => matrix other row column) region point)
    (hpositive : 0 < matrix point normal normal) :
    ContDiffAt ℝ ∞ (boundaryCoefficient normal matrix) point := by
  apply boundaryCoefficient_contDiffAt_of_projection normal
  · simpa only [normalProjection_fix normal hpoint] using hregion
  · simpa only [normalProjection_fix normal hpoint] using hmatrix
  · simpa only [normalProjection_fix normal hpoint] using hpositive

theorem boundaryCoefficient_contDiffOn (normal : Fin dimension)
    {matrix : CoordinateSpace dimension → CoordinateMatrix dimension}
    {region : Set (CoordinateSpace dimension)}
    (hregion : ∀ point ∈ region,
      region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}] point)
    (hmatrix : ∀ row column, ContDiffOn ℝ ∞ (fun other => matrix other row column) region)
    (hpositive : ∀ point ∈ region, 0 < matrix point normal normal) :
    ContDiffOn ℝ ∞ (boundaryCoefficient normal matrix)
      (NeumannReflection.normalProjection normal ⁻¹' region) := by
  intro point hpoint
  exact (boundaryCoefficient_contDiffAt_of_projection normal (hregion _ hpoint)
    (fun row column => hmatrix row column _ hpoint) (hpositive _ hpoint)).contDiffWithinAt

def shearEquiv (normal : Fin dimension) (coefficient : CoordinateSpace dimension)
    (hnormal : coefficient normal = 0) :
    CoordinateSpace dimension ≃L[ℝ] CoordinateSpace dimension :=
  (LinearEquiv.transvection
    (f := (EuclideanSpace.proj normal).toLinearMap) (v := coefficient) hnormal).toContinuousLinearEquiv

theorem shearEquiv_toContinuousLinearMap (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension) (hnormal : coefficient normal = 0) :
    (shearEquiv normal coefficient hnormal).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (CoordinateSpace dimension) +
        (EuclideanSpace.proj normal).smulRight coefficient := by
  ext vector index
  rfl

theorem shearEquiv_basis_coordinates (normal : Fin dimension)
    (coefficient : CoordinateSpace dimension) (hnormal : coefficient normal = 0)
    (row column : Fin dimension) :
    shearEquiv normal coefficient hnormal (EuclideanSpace.single column 1) row =
      shearJacobian normal (fun index => coefficient index) row column := by
  by_cases hcolumn : column = normal
  · subst column
    simp [shearEquiv, LinearMap.transvection, shearJacobian, shearRankOne,
      Matrix.vecMulVec_apply, Matrix.one_apply, PiLp.single_apply, mul_comm]
  · have hreverse : normal ≠ column := Ne.symm hcolumn
    simp [shearEquiv, LinearMap.transvection, shearJacobian, shearRankOne,
      Matrix.vecMulVec_apply, Matrix.one_apply, PiLp.single_apply,
      hcolumn, hreverse, mul_comm]

theorem shearMap_hasFDerivAt_interface (normal : Fin dimension)
    {coefficient : CoordinateSpace dimension → CoordinateSpace dimension}
    {point : CoordinateSpace dimension} (hcoefficient : DifferentiableAt ℝ coefficient point)
    (hpoint : point normal = 0) :
    HasFDerivAt (shearMap normal coefficient)
      (ContinuousLinearMap.id ℝ (CoordinateSpace dimension) +
        (EuclideanSpace.proj normal).smulRight (coefficient point)) point := by
  have hderivative := (hasFDerivAt_id point).add
    ((EuclideanSpace.proj normal).hasFDerivAt.smul hcoefficient.hasFDerivAt)
  change HasFDerivAt (shearMap normal coefficient)
    (ContinuousLinearMap.id ℝ (CoordinateSpace dimension) +
      (point normal • fderiv ℝ coefficient point +
        (EuclideanSpace.proj normal).smulRight (coefficient point))) point at hderivative
  have hzero : (0 : ℝ) • fderiv ℝ coefficient point = 0 := by
    ext vector index
    change (0 : ℝ) * (fderiv ℝ coefficient point vector) index = 0
    exact zero_mul _
  simpa only [hpoint, hzero, zero_add] using hderivative

theorem exists_shear_localHomeomorph (normal : Fin dimension)
    {coefficient : CoordinateSpace dimension → CoordinateSpace dimension}
    {point : CoordinateSpace dimension} (hcoefficient : ContDiffAt ℝ ∞ coefficient point)
    (hnormal : ∀ point, coefficient point normal = 0)
    (hpoint : point normal = 0) :
    ∃ chart : OpenPartialHomeomorph (CoordinateSpace dimension) (CoordinateSpace dimension),
      (chart : CoordinateSpace dimension → CoordinateSpace dimension) = shearMap normal coefficient ∧
      point ∈ chart.source ∧ point ∈ chart.target ∧
      (∀ other ∈ chart.source, chart other normal = other normal) ∧
      (∀ other ∈ chart.target, chart.symm other normal = other normal) := by
  let derivative := shearEquiv normal (coefficient point) (hnormal point)
  have hderivative : HasFDerivAt (shearMap normal coefficient)
      derivative.toContinuousLinearMap point := by
    rw [shearEquiv_toContinuousLinearMap]
    exact shearMap_hasFDerivAt_interface normal (hcoefficient.differentiableAt (by simp)) hpoint
  have hsmooth := shearMap_contDiffAt normal hcoefficient
  let chart := hsmooth.toOpenPartialHomeomorph (shearMap normal coefficient) hderivative (by simp)
  have hsource : point ∈ chart.source := hsmooth.mem_toOpenPartialHomeomorph_source hderivative (by simp)
  have htarget : point ∈ chart.target := by
    have h := hsmooth.image_mem_toOpenPartialHomeomorph_target hderivative (by simp)
    simpa only [shearMap_fix_interface normal coefficient point hpoint] using h
  refine ⟨chart, rfl, hsource, htarget, ?_, ?_⟩
  · exact fun other _ => shearMap_normal normal coefficient hnormal other
  · intro other hother
    have h := congrArg (fun vector : CoordinateSpace dimension => vector normal) (chart.right_inv hother)
    change shearMap normal coefficient (chart.symm other) normal = other normal at h
    rw [shearMap_normal normal coefficient hnormal] at h
    exact h

theorem exists_orthogonalizing_localHomeomorph (normal : Fin dimension)
    {matrix : CoordinateSpace dimension → CoordinateMatrix dimension}
    {region : Set (CoordinateSpace dimension)} {point : CoordinateSpace dimension}
    (hpoint : point normal = 0)
    (hregion : region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}] point)
    (hmatrix : ∀ row column, ContDiffWithinAt ℝ ∞ (fun other => matrix other row column) region point)
    (hpositive : (matrix point).PosDef) :
    ∃ chart : OpenPartialHomeomorph (CoordinateSpace dimension) (CoordinateSpace dimension),
      (chart : CoordinateSpace dimension → CoordinateSpace dimension) =
        shearMap normal (boundaryCoefficient normal matrix) ∧
      point ∈ chart.source ∧ point ∈ chart.target ∧
      (∀ other ∈ chart.source, chart other normal = other normal) ∧
      (∀ other ∈ chart.target, chart.symm other normal = other normal) ∧
      (∀ row, row ≠ normal →
        transformedInverse normal (fun index => boundaryCoefficient normal matrix point index)
          (matrix point) row normal = 0) ∧
      (∀ column, column ≠ normal →
        transformedInverse normal (fun index => boundaryCoefficient normal matrix point index)
          (matrix point) normal column = 0) := by
  obtain ⟨chart, hchart, hsource, htarget, hforward, hinverse⟩ :=
    exists_shear_localHomeomorph normal
      (boundaryCoefficient_contDiffAt normal hpoint hregion hmatrix hpositive.diag_pos)
      (boundaryCoefficient_normal normal matrix) hpoint
  refine ⟨chart, hchart, hsource, htarget, hforward, hinverse, ?_⟩
  have hcoefficient : (fun index => boundaryCoefficient normal matrix point index) =
      orthogonalizingCoefficient normal (matrix point) := by
    funext index
    simp only [boundaryCoefficient, PiLp.toLp_apply, normalProjection_fix normal hpoint]
  rw [hcoefficient]
  exact transformedInverse_mixed_zero_of_posDef normal (matrix point) hpositive

theorem exists_smooth_orthogonalizing_chart (normal : Fin dimension)
    {matrix : CoordinateSpace dimension → CoordinateMatrix dimension}
    {region : Set (CoordinateSpace dimension)}
    (hregion : ∀ point ∈ region,
      region ∈ 𝓝[{other : CoordinateSpace dimension | 0 ≤ other normal}] point)
    (hmatrix : ∀ row column, ContDiffOn ℝ ∞ (fun other => matrix other row column) region)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    {point : CoordinateSpace dimension} (hpoint : point ∈ region) (hzero : point normal = 0) :
    ∃ chart : OpenPartialHomeomorph (CoordinateSpace dimension) (CoordinateSpace dimension),
      point ∈ chart.source ∧ point ∈ chart.target ∧
      chart.source ⊆ NeumannReflection.normalProjection normal ⁻¹' region ∧
      (chart : CoordinateSpace dimension → CoordinateSpace dimension) =
        shearMap normal (boundaryCoefficient normal matrix) ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ other ∈ chart.source, chart other normal = other normal) ∧
      (∀ other ∈ chart.target, chart.symm other normal = other normal) ∧
      (∀ other ∈ chart.source, other normal = 0 → ∀ row, row ≠ normal →
        transformedInverse normal (fun index => boundaryCoefficient normal matrix other index)
          (matrix other) row normal = 0) := by
  let coefficient := boundaryCoefficient normal matrix
  let domain := NeumannReflection.normalProjection normal ⁻¹' region
  have hopen : IsOpen domain := normalProjection_preimage_open normal hregion
  have hcoefficient : ContDiffOn ℝ ∞ coefficient domain :=
    boundaryCoefficient_contDiffOn normal hregion hmatrix
      (fun other hother => (hpositive other hother).diag_pos)
  have hdomain : point ∈ domain := by
    change NeumannReflection.normalProjection normal point ∈ region
    simpa only [normalProjection_fix normal hzero] using hpoint
  have hfunction : ContDiffOn ℝ ∞ (shearMap normal coefficient) domain :=
    contDiffOn_id.add ((EuclideanSpace.proj normal).contDiff.contDiffOn.smul hcoefficient)
  let derivative := shearEquiv normal (coefficient point) (boundaryCoefficient_normal normal matrix point)
  have hderivative : HasFDerivAt (shearMap normal coefficient) derivative.toContinuousLinearMap point := by
    rw [shearEquiv_toContinuousLinearMap]
    have hdifferentiable :=
      ((hcoefficient point hdomain).contDiffAt (hopen.mem_nhds hdomain)).differentiableAt (by simp)
    exact shearMap_hasFDerivAt_interface normal hdifferentiable hzero
  obtain ⟨chart, hsource, hsubset, hchart, hforwardSmooth, hinverseSmooth⟩ :=
    exists_smooth_local_inverse hopen hfunction hdomain derivative hderivative
  have htarget : point ∈ chart.target := by
    have h := chart.map_source hsource
    rw [hchart, shearMap_fix_interface normal coefficient point hzero] at h
    exact h
  refine ⟨chart, hsource, htarget, hsubset, hchart, hforwardSmooth, hinverseSmooth, ?_, ?_, ?_⟩
  · intro other _
    rw [hchart]
    exact shearMap_normal normal coefficient (boundaryCoefficient_normal normal matrix) other
  · intro other hother
    have h := congrArg (fun vector : CoordinateSpace dimension => vector normal) (chart.right_inv hother)
    rw [hchart, shearMap_normal normal coefficient (boundaryCoefficient_normal normal matrix)] at h
    exact h
  · intro other hother hnormal row hrow
    have hmember : other ∈ region := by
      have h := hsubset hother
      change NeumannReflection.normalProjection normal other ∈ region at h
      simpa only [normalProjection_fix normal hnormal] using h
    have hequal : (fun index => boundaryCoefficient normal matrix other index) =
        orthogonalizingCoefficient normal (matrix other) := by
      funext index
      simp only [boundaryCoefficient, PiLp.toLp_apply, normalProjection_fix normal hnormal]
    rw [hequal]
    exact transformedInverse_normal_column normal (matrix other) (hpositive other hmember).diag_pos row hrow

end JSPPenrose.BoundaryShear

namespace JSPPenrose.BoundaryPoint

open Manifold
open scoped ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem inverseMetricInBoundaryCoordinates_entry_contDiffOn
    (center : BoundaryPoint M) (data : SmoothInitialData M) (row column : SpatialIndex) :
    ContDiffOn ℝ ∞ (fun point => (metricInBoundaryCoordinates center data point)⁻¹ row column)
      (extChartAt (𝓡∂ 3) center.val).target := by
  let metric := metricInBoundaryCoordinates center data
  let region := (extChartAt (𝓡∂ 3) center.val).target
  have hmetric : ContDiffOn ℝ ∞ metric region := metricInBoundaryCoordinates_contDiffOn center data
  have hentry (first second : SpatialIndex) :
      ContDiffOn ℝ ∞ (fun point => metric point first second) region :=
    (contDiffOn_pi.mp (contDiffOn_pi.mp hmetric first)) second
  have hdet (field : TensorField)
      (hfield : ∀ first second, ContDiffOn ℝ ∞ (fun point => field point first second) region) :
      ContDiffOn ℝ ∞ (fun point => (field point).det) region := by
    classical
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun permutation _ =>
      contDiffOn_const.mul (contDiffOn_prod fun index _ => hfield (permutation index) index)
  have hadjugate : ContDiffOn ℝ ∞ (fun point => (metric point).adjugate row column) region := by
    simp only [Matrix.adjugate_apply]
    apply hdet
    intro first second
    by_cases hfirst : first = column
    · subst first
      simp only [Matrix.updateRow_self]
      change ContDiffOn ℝ ∞
        (fun _ : SpatialPoint => (Pi.single row (1 : ℝ) : SpatialIndex → ℝ) second) region
      exact contDiffOn_const
    · simpa only [Matrix.updateRow_ne hfirst] using hentry first second
  have hdetNonzero : ∀ point ∈ region, (metric point).det ≠ 0 :=
    fun point hpoint => (metricInBoundaryCoordinates_posDef center data hpoint).det_pos.ne'
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((hdet metric hentry).inv hdetNonzero).mul hadjugate

theorem exists_smooth_orthogonalizing_boundary_coordinates
    (center : BoundaryPoint M) (data : SmoothInitialData M) :
    let metric := metricInBoundaryCoordinates center data
    let inverseMetric := fun point => (metric point)⁻¹
    let coordinate := (extChartAt (𝓡∂ 3) center.val) center.val
    ∃ chart : OpenPartialHomeomorph SpatialPoint SpatialPoint,
      coordinate ∈ chart.source ∧ coordinate ∈ chart.target ∧
      chart.source ⊆ NeumannReflection.normalProjection 0 ⁻¹'
        (extChartAt (𝓡∂ 3) center.val).target ∧
      (chart : SpatialPoint → SpatialPoint) =
        BoundaryShear.shearMap 0 (BoundaryShear.boundaryCoefficient 0 inverseMetric) ∧
      ContDiffOn ℝ ∞ chart chart.source ∧ ContDiffOn ℝ ∞ chart.symm chart.target ∧
      (∀ other ∈ chart.source, chart other 0 = other 0) ∧
      (∀ other ∈ chart.target, chart.symm other 0 = other 0) ∧
      (∀ other ∈ chart.source, other 0 = 0 → ∀ row, row ≠ 0 →
        BoundaryShear.transformedInverse 0
          (fun index => BoundaryShear.boundaryCoefficient 0 inverseMetric other index)
          (inverseMetric other) row 0 = 0) := by
  dsimp only
  apply BoundaryShear.exists_smooth_orthogonalizing_chart 0
  · intro point hpoint
    simpa only [range_modelWithCornersEuclideanHalfSpace] using
      (extChartAt_target_mem_nhdsWithin_of_mem hpoint)
  · exact inverseMetricInBoundaryCoordinates_entry_contDiffOn center data
  · intro point hpoint
    exact (metricInBoundaryCoordinates_posDef center data hpoint).inv
  · exact (extChartAt (𝓡∂ 3) center.val).map_source (mem_extChartAt_source center.val)
  · exact height_on_boundary center center (_root_.mem_chart_source (EuclideanHalfSpace 3) center.val)

end JSPPenrose.BoundaryPoint
