module

public import FacePenrose.ProductFaceMetric

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.ClosedFloorEstimates

open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise
open NeumannReflection

/-- The coordinate covariant Hessian formed with derivatives on the closed half-space. -/
def faceHessian (normal : SpatialIndex) (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) (row column : SpatialIndex) : ℝ :=
  withinPartial normal row (withinPartial normal column function) point -
    ∑ index, coordinateChristoffelWithin metric (closedUpperHalfSpace normal) point index row column *
      withinPartial normal index function point

/-- The metric norm squared of the within differential. -/
def faceSlopeSquare (normal : SpatialIndex) (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) : ℝ :=
  ∑ row, ∑ column,
    (metric point)⁻¹ row column * withinPartial normal row function point *
      withinPartial normal column function point

theorem faceSlopeSquare_eq_dotProduct (normal : SpatialIndex) (metric : TensorField)
    (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    let covector : CartesianPoint := fun index => withinPartial normal index function point
    faceSlopeSquare normal metric function point = covector ⬝ᵥ ((metric point)⁻¹ *ᵥ covector) := by
  dsimp only
  symm
  unfold faceSlopeSquare dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro row _
  rw [dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro column _
  ring

private theorem withinPartial_differentiableWithinAt
    (normal index : SpatialIndex) {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point) :
    DifferentiableWithinAt ℝ (withinPartial normal index function)
      (closedUpperHalfSpace normal) point := by
  have hderivative : ContDiffWithinAt ℝ 1 (withinPartial normal index function)
      (closedUpperHalfSpace normal) point :=
    (hfunction.fderivWithin_right (uniqueDiffOn_closedUpperHalfSpace normal)
      (by norm_num) hpoint).clm_apply contDiffWithinAt_const
  exact hderivative.differentiableWithinAt (by norm_num)

/-- A constant Dirichlet trace gives a zero tangential Hessian at a product face.
An elliptic first equation with zero trace source then gives the zero normal-normal entry. -/
theorem normal_second_derivative_eq_zero_of_product_face
    (normal : SpatialIndex) (metric : TensorField) (function : SpatialPoint → ℝ)
    (base : SpatialPoint) (radius : ℝ) {point : SpatialPoint}
    (hpoint : point ∈ ball base radius) (hface : point normal = 0)
    (hfunction : ∀ other ∈ ball base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) other)
    (htrace : ∀ other ∈ ball base radius, other normal = 0 → function other = 0)
    (hconnection : ∀ row column,
      coordinateChristoffelWithin metric (closedUpperHalfSpace normal) point normal row column = 0)
    (principal : CovariantTensor) (hpositive : 0 < principal normal normal)
    (hmixed : ∀ index, index ≠ normal →
      principal index normal = 0 ∧ principal normal index = 0)
    (hfirst : (∑ row, ∑ column, principal row column *
      faceHessian normal metric function point row column) = 0) :
    withinPartial normal normal (withinPartial normal normal function) point = 0 := by
  have hhalf (other : SpatialPoint) (hzero : other normal = 0) :
      other ∈ closedUpperHalfSpace normal := by
    change 0 ≤ other normal
    rw [hzero]
  have hpartial (index : SpatialIndex) (hindex : index ≠ normal)
      (other : SpatialPoint) (hother : other ∈ ball base radius) (hzero : other normal = 0) :
      withinPartial normal index function other = 0 :=
    withinPartial_tangent_zero_of_trace normal index hindex base radius hother hzero
      ((hfunction other ⟨hother, hhalf other hzero⟩).differentiableWithinAt (by norm_num)) htrace
  have hreduce (row column : SpatialIndex) : faceHessian normal metric function point row column =
      withinPartial normal row (withinPartial normal column function) point := by
    unfold faceHessian
    rw [show (∑ index, coordinateChristoffelWithin metric (closedUpperHalfSpace normal)
            point index row column * withinPartial normal index function point) = 0 from ?_, sub_zero]
    apply Finset.sum_eq_zero
    intro index _
    by_cases hindex : index = normal
    · subst index
      rw [hconnection, zero_mul]
    · rw [hpartial index hindex point hpoint hface, mul_zero]
  have htangent (row column : SpatialIndex) (hrow : row ≠ normal) (hcolumn : column ≠ normal) :
      faceHessian normal metric function point row column = 0 := by
    rw [hreduce]
    exact withinPartial_tangent_zero_of_trace normal row hrow base radius hpoint hface
      (withinPartial_differentiableWithinAt normal column (hhalf point hface)
        (hfunction point ⟨hpoint, hhalf point hface⟩))
      (hpartial column hcolumn)
  have hcontract : (∑ row, ∑ column, principal row column *
      faceHessian normal metric function point row column) =
      principal normal normal * faceHessian normal metric function point normal normal := by
    rw [Finset.sum_eq_single normal, Finset.sum_eq_single normal]
    · intro column _ hcolumn
      rw [(hmixed column hcolumn).2, zero_mul]
    · simp
    · intro row _ hrow
      apply Finset.sum_eq_zero
      intro column _
      by_cases hcolumn : column = normal
      · subst column
        rw [(hmixed row hrow).1, zero_mul]
      · rw [htangent row column hrow hcolumn, mul_zero]
    · simp
  rw [hcontract, hreduce] at hfirst
  exact (mul_eq_zero.mp hfirst).resolve_left hpositive.ne'

theorem faceSlopeSquare_differentiableWithinAt
    (normal : SpatialIndex) (metric : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point)
    (hinverse : ∀ row column, DifferentiableWithinAt ℝ (fun other => (metric other)⁻¹ row column)
      (closedUpperHalfSpace normal) point) :
    DifferentiableWithinAt ℝ (faceSlopeSquare normal metric function)
      (closedUpperHalfSpace normal) point := by
  apply DifferentiableWithinAt.fun_sum
  intro row _
  apply DifferentiableWithinAt.fun_sum
  intro column _
  exact ((hinverse row column).mul (withinPartial_differentiableWithinAt normal row hpoint hfunction)).mul
    (withinPartial_differentiableWithinAt normal column hpoint hfunction)

theorem faceSlopeSquare_normal_derivative_eq_zero
    (normal : SpatialIndex) (metric : TensorField) (function : SpatialPoint → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ closedUpperHalfSpace normal)
    (hfunction : ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point)
    (hinverse : ∀ row column, DifferentiableWithinAt ℝ (fun other => (metric other)⁻¹ row column)
      (closedUpperHalfSpace normal) point)
    (hinverseNormal : ∀ᶠ other in 𝓝[closedUpperHalfSpace normal] point, ∀ index,
      (metric other)⁻¹ normal index = (if index = normal then 1 else 0) ∧
        (metric other)⁻¹ index normal = (if index = normal then 1 else 0))
    (htangent : ∀ index, index ≠ normal → withinPartial normal index function point = 0)
    (hsecond : withinPartial normal normal (withinPartial normal normal function) point = 0) :
    withinPartial normal normal (faceSlopeSquare normal metric function) point = 0 := by
  let half := closedUpperHalfSpace normal
  let direction := spatialDirection normal
  let derivative := fun index => withinPartial normal index function
  let entry := fun row column other => (metric other)⁻¹ row column
  have hu : UniqueDiffWithinAt ℝ half point := uniqueDiffOn_closedUpperHalfSpace normal point hpoint
  have hd (index : SpatialIndex) : DifferentiableWithinAt ℝ (derivative index) half point :=
    withinPartial_differentiableWithinAt normal index hpoint hfunction
  have hii (row column : SpatialIndex) : DifferentiableWithinAt ℝ (entry row column) half point :=
    hinverse row column
  have hdiag : fderivWithin ℝ (entry normal normal) half point = 0 := by
    have heq : entry normal normal =ᶠ[𝓝[half] point] fun _ => (1 : ℝ) :=
      hinverseNormal.mono fun other hother => by
        simpa [entry] using (hother normal).1
    rw [heq.fderivWithin_eq (heq.eq_of_nhdsWithin hpoint), fderivWithin_const_apply]
  have hsecondEval : fderivWithin ℝ (derivative normal) half point direction = 0 := hsecond
  have htangentEval (index : SpatialIndex) (hindex : index ≠ normal) :
      derivative index point = 0 := htangent index hindex
  have hnormalEntry := hinverseNormal.self_of_nhdsWithin hpoint
  have htermDiff (row column : SpatialIndex) :
      DifferentiableWithinAt ℝ
        (fun other => entry row column other * derivative row other * derivative column other)
          half point := ((hii row column).mul (hd row)).mul (hd column)
  have hterm (row column : SpatialIndex) :
      fderivWithin ℝ
        (fun other => entry row column other * derivative row other * derivative column other)
          half point direction = 0 := by
    rw [fderivWithin_fun_mul (c := fun other => entry row column other * derivative row other) hu
        ((hii row column).mul (hd row)) (hd column),
      fderivWithin_fun_mul hu (hii row column) (hd row)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    by_cases hrow : row = normal
    · subst row
      by_cases hcolumn : column = normal
      · subst column
        simp only [hdiag, hsecondEval, _root_.zero_apply, mul_zero, add_zero]
      · have hmixed : entry normal column point = 0 := by
          simpa only [entry, ite_eq_right hcolumn] using (hnormalEntry column).1
        simp [htangentEval column hcolumn, hmixed]
    · by_cases hcolumn : column = normal
      · subst column
        have hmixed : entry row normal point = 0 := by
          simpa only [entry, ite_eq_right hrow] using (hnormalEntry row).2
        simp [htangentEval row hrow, hmixed]
      · simp [htangentEval row hrow, htangentEval column hcolumn]
  change fderivWithin ℝ
    (fun other => ∑ row, ∑ column,
      entry row column other * derivative row other * derivative column other)
        half point direction = 0
  rw [fderivWithin_fun_sum hu (fun row _ => .fun_sum (fun column _ => htermDiff row column))]
  simp only [_root_.sum_apply,
    fderivWithin_fun_sum hu (fun column _ => htermDiff _ column), hterm, Finset.sum_const_zero]

end JSPPenrose.ClosedFloorEstimates
