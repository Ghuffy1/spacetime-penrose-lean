module

public import JSPPenrose.CoupledMetricFlux
public import JSPPenrose.EllipticCoordinateOperator
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
The continuous positive square root gives a concrete linear frame for
a nonnegative coordinate matrix. Its Gram operator is that matrix.
-/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open scoped MatrixOrder Matrix.Norms.L2Operator

def positiveMatrixFrame (matrix : CovariantTensor) : SpatialPoint →L[ℝ] SpatialPoint :=
  Elliptic.matrixCLM (CFC.sqrt matrix)

theorem positiveMatrixFrame_gram (matrix : CovariantTensor) (hmatrix : matrix.PosSemidef) :
    (positiveMatrixFrame matrix).adjoint.comp (positiveMatrixFrame matrix) =
      Elliptic.matrixCLM matrix := by
  have hstar : star (CFC.sqrt matrix) = CFC.sqrt matrix := (CFC.sqrt_nonneg matrix).star_eq
  have hadjoint : (positiveMatrixFrame matrix).adjoint = positiveMatrixFrame matrix := by
    change star ((Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)) =
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)
    rw [← map_star, hstar]
  rw [hadjoint, ← ContinuousLinearMap.mul_def]
  change (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix) *
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix) =
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) matrix
  rw [← map_mul, CFC.sqrt_mul_sqrt_self matrix hmatrix.nonneg]

theorem positiveMatrixFrame_norm_sq (matrix : CovariantTensor) (hmatrix : matrix.PosSemidef)
    (covector : SpatialPoint) :
    ‖positiveMatrixFrame matrix covector‖ ^ 2 =
      inner ℝ covector (Elliptic.matrixCLM matrix covector) := by
  rw [frame_norm_sq_eq_gram, positiveMatrixFrame_gram matrix hmatrix]

variable {X : Type*} [TopologicalSpace X]

theorem positiveMatrixFrame_continuous (matrix : X → CovariantTensor)
    (hcontinuous : Continuous matrix) (hpositive : ∀ point, (matrix point).PosSemidef) :
    Continuous (fun point => positiveMatrixFrame (matrix point)) := by
  have hsqrt : Continuous (fun point => CFC.sqrt (matrix point)) :=
    CFC.continuousOn_sqrt.comp_continuous hcontinuous (fun point => (hpositive point).nonneg)
  exact ((Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional).comp hsqrt

theorem positiveMatrixFrame_norm_bound (matrix : CovariantTensor) (hmatrix : matrix.PosSemidef)
    (bound : ℝ) (hbound : ‖matrix‖ ≤ bound) :
    ‖positiveMatrixFrame matrix‖ ≤ Real.sqrt bound := by
  change ‖(Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)) (CFC.sqrt matrix)‖ ≤ _
  rw [Matrix.l2_opNorm_toEuclideanCLM, CFC.norm_sqrt matrix hmatrix.nonneg]
  exact Real.sqrt_le_sqrt hbound

theorem positiveMatrixProfileFlux_formula (scale : ℝ) (hscale : 0 < scale)
    (matrix : X → CovariantTensor) (hpositive : ∀ point, (matrix point).PosSemidef)
    (density prescribed : X → ℝ) (point : X) (covector : SpatialPoint) :
    metricProfileFlux scale hscale (fun point => positiveMatrixFrame (matrix point))
      density prescribed point covector =
        (density point * fluxWeight (profileLapse scale)
          (profileHeight scale hscale (prescribed point, positiveMatrixFrame (matrix point) covector))
          (positiveMatrixFrame (matrix point) covector)) • Elliptic.matrixCLM (matrix point) covector := by
  rw [metricProfileFlux_gram, positiveMatrixFrame_gram _ (hpositive point)]

end

end JSPPenrose.CoupledWarp
