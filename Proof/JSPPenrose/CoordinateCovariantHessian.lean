module

public import JSPPenrose.AxialHessianCoercivity
public import JSPPenrose.CompactFlatHessianEstimate
public import JSPPenrose.LocalHessianDerivativeLimit
public import JSPPenrose.ScalarEnergyEstimate

/-! Coordinate Hessian bounds with an explicit Christoffel error. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped BigOperators ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev

namespace CoordinateCovariantHessian

theorem connection_pairing_sq_le
    (connection : SpatialIndex → SpatialIndex → SpatialIndex → ℝ)
    (covector : SpatialPoint) (error : ℝ) (herror : 0 ≤ error)
    (hconnection : ∀ upper row column, |connection upper row column| ≤ error)
    (row column : SpatialIndex) :
    (∑ upper, connection upper row column * covector upper) ^ 2 ≤
      3 * error ^ 2 * ‖covector‖ ^ 2 := by
  have hsum : (∑ upper, (connection upper row column) ^ 2) ≤ 3 * error ^ 2 := by
    calc
      _ ≤ ∑ _upper : SpatialIndex, error ^ 2 := by
        apply Finset.sum_le_sum
        intro upper _
        have h := (sq_le_sq₀ (abs_nonneg (connection upper row column)) herror).mpr
          (hconnection upper row column)
        simpa only [sq_abs] using h
      _ = _ := by simp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset SpatialIndex)
    (fun upper => connection upper row column) (fun upper => covector upper)
  have hcsNorm : (∑ upper, connection upper row column * covector upper) ^ 2 ≤
      (∑ upper, (connection upper row column) ^ 2) * ‖covector‖ ^ 2 := by
    simpa only [EuclideanSpace.real_norm_sq_eq] using hcs
  exact hcsNorm.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg _))

theorem sum_sq_le_covariant_add_connection
    (ordinary covariant : SpatialIndex → SpatialIndex → ℝ)
    (connection : SpatialIndex → SpatialIndex → SpatialIndex → ℝ)
    (covector : SpatialPoint) (error : ℝ) (herror : 0 ≤ error)
    (hconnection : ∀ upper row column, |connection upper row column| ≤ error)
    (hidentity : ∀ row column, ordinary row column = covariant row column +
      ∑ upper, connection upper row column * covector upper) :
    (∑ row, ∑ column, (ordinary row column) ^ 2) ≤
      2 * (∑ row, ∑ column, (covariant row column) ^ 2) +
        54 * error ^ 2 * ‖covector‖ ^ 2 := by
  have hentry (row column : SpatialIndex) : (ordinary row column) ^ 2 ≤
      2 * (covariant row column) ^ 2 + 6 * error ^ 2 * ‖covector‖ ^ 2 := by
    have h := connection_pairing_sq_le connection covector error herror hconnection row column
    rw [hidentity row column]
    nlinarith only [h, sq_nonneg (covariant row column -
      ∑ upper, connection upper row column * covector upper)]
  calc
    _ ≤ ∑ row : SpatialIndex, ∑ column : SpatialIndex,
        (2 * (covariant row column) ^ 2 + 6 * error ^ 2 * ‖covector‖ ^ 2) :=
      Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hentry row column
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem tensor_coordinate_square_le
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (tensor : V →L[ℝ] V →L[ℝ] ℝ) (vectors : SpatialIndex → V)
    (bound : ℝ) (hbound : 0 ≤ bound) (hvectors : ∀ row, ‖vectors row‖ ^ 2 ≤ bound) :
    (∑ row, ∑ column, (tensor (vectors row) (vectors column)) ^ 2) ≤
      9 * bound ^ 2 * MetricContraction.normSq tensor := by
  have hnorm := MetricContraction.normSq_nonneg tensor
  have hentry (row column : SpatialIndex) :
      (tensor (vectors row) (vectors column)) ^ 2 ≤ bound ^ 2 * MetricContraction.normSq tensor := by
    calc
      _ ≤ MetricContraction.normSq tensor * ‖vectors row‖ ^ 2 * ‖vectors column‖ ^ 2 :=
        MetricContraction.apply_sq_le_normSq_mul_norm_sq tensor _ _
      _ ≤ MetricContraction.normSq tensor * bound * bound := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (hvectors row) hnorm
        · exact hvectors column
        · exact sq_nonneg _
        · exact mul_nonneg hnorm hbound
      _ = _ := by ring
  calc
    _ ≤ ∑ _row : SpatialIndex, ∑ _column : SpatialIndex,
        bound ^ 2 * MetricContraction.normSq tensor :=
      Finset.sum_le_sum fun row _ => Finset.sum_le_sum fun column _ => hentry row column
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

end CoordinateCovariantHessian

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinate_vector_norm_sq_eq_diagonal
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) (row : SpatialIndex) :
    data.tangentNorm (chart.chart.symm point)
      (chart.coordinateVector row (chart.chart.symm point)) ^ 2 =
        chart.metricInCoordinates data point row row := by
  simp only [data.tangentNorm_sq, chart.coordinateVector_in_chart row hpoint, metricInCoordinates]

theorem coordinate_gradient_norm_sq_le
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hsmooth : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point))
    (bound : ℝ) (hbound : 0 ≤ bound)
    (hdiagonal : ∀ row, chart.metricInCoordinates data point row row ≤ bound) :
    ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 ≤
      3 * bound * data.tangentNorm (chart.chart.symm point)
        (data.gradient function (chart.chart.symm point)) ^ 2 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hentry (row : SpatialIndex) :
      (gradient (function ∘ chart.chart.symm) point row) ^ 2 ≤
        bound * data.tangentNorm (chart.chart.symm point)
          (data.gradient function (chart.chart.symm point)) ^ 2 := by
    rw [gradient_coordinate_apply,
      ← chart.coordinateVector_derivative row hpoint hsmooth, ← data.gradient_pairing]
    have hcs := real_inner_mul_inner_self_le
      (data.gradient function (chart.chart.symm point))
      (chart.coordinateVector row (chart.chart.symm point))
    have hvector : ‖chart.coordinateVector row (chart.chart.symm point)‖ ^ 2 ≤ bound := by
      simpa only [← data.tangentNorm_eq_bundle_norm,
        chart.coordinate_vector_norm_sq_eq_diagonal data hpoint row] using hdiagonal row
    change (inner ℝ (data.gradient function (chart.chart.symm point))
      (chart.coordinateVector row (chart.chart.symm point))) ^ 2 ≤ _
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    have hcsSquare : (inner ℝ (data.gradient function (chart.chart.symm point))
        (chart.coordinateVector row (chart.chart.symm point))) ^ 2 ≤
          ‖data.gradient function (chart.chart.symm point)‖ ^ 2 *
            ‖chart.coordinateVector row (chart.chart.symm point)‖ ^ 2 := by
      simpa only [pow_two] using hcs
    have hsquare : (inner ℝ (data.gradient function (chart.chart.symm point))
        (chart.coordinateVector row (chart.chart.symm point))) ^ 2 ≤
          ‖data.gradient function (chart.chart.symm point)‖ ^ 2 * bound := by
      exact hcsSquare.trans
        (mul_le_mul_of_nonneg_left hvector (sq_nonneg _))
    simpa only [data.tangentNorm_eq_bundle_norm, mul_comm] using hsquare
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _row : SpatialIndex, bound * data.tangentNorm (chart.chart.symm point)
        (data.gradient function (chart.chart.symm point)) ^ 2 :=
      Finset.sum_le_sum fun row _ => hentry row
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem hessian_normSquare_eq_coordinate
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    data.intrinsicTensorNormSq (data.hessianTensor function) (chart.chart.symm point) =
      tensorNormSq (chart.metricInCoordinates data)
        (coordinateHessian (chart.metricInCoordinates data) (function ∘ chart.chart.symm)) point := by
  have hcomponents : chart.tensorComponents (data.hessianTensor function) point =
      coordinateHessian (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point := by
    ext row column
    change data.hessianTensor function (chart.chart.symm point)
      (chart.inverseDifferential point (spatialDirection row))
      (chart.inverseDifferential point (spatialDirection column)) = _
    rw [← chart.coordinateVector_in_chart row hpoint, ← chart.coordinateVector_in_chart column hpoint]
    exact chart.hessianTensor_eq_coordinates_of_contMDiffAt_two data function row column hpoint hsmooth
  rw [chart.intrinsicTensorNormSq_eq_coordinates data (data.hessianTensor function) hpoint]
  unfold tensorNormSq
  simp only [hcomponents]

theorem hessianSquare_le_intrinsic_add_christoffel
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point))
    (bound error : ℝ) (hbound : 0 ≤ bound) (herror : 0 ≤ error)
    (hdiagonal : ∀ row, chart.metricInCoordinates data point row row ≤ bound)
    (hconnection : ∀ upper row column,
      |coordinateChristoffel (chart.metricInCoordinates data) point upper row column| ≤ error) :
    CompactFlatHessian.hessianSquare (function ∘ chart.chart.symm) point ≤
      18 * bound ^ 2 * data.intrinsicTensorNormSq (data.hessianTensor function)
        (chart.chart.symm point) +
      54 * error ^ 2 * ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 := by
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let vectors := fun row => chart.coordinateVector row (chart.chart.symm point)
  let tensor := data.hessianTensor function (chart.chart.symm point)
  have hvectors (row : SpatialIndex) : ‖vectors row‖ ^ 2 ≤ bound := by
    simpa only [vectors, ← data.tangentNorm_eq_bundle_norm,
      chart.coordinate_vector_norm_sq_eq_diagonal data hpoint row] using hdiagonal row
  have hidentity (row column : SpatialIndex) :
      partialD row (partialD column (function ∘ chart.chart.symm)) point =
        tensor (vectors row) (vectors column) + ∑ upper,
          coordinateChristoffel (chart.metricInCoordinates data) point upper row column *
            gradient (function ∘ chart.chart.symm) point upper := by
    have h := chart.hessianTensor_eq_coordinates_of_contMDiffAt_two
      data function row column hpoint hsmooth
    simp only [coordinateHessian, gradient_coordinate_apply,
      ← partialD_eq_partialDerivative] at h ⊢
    change _ = tensor (vectors row) (vectors column) + _
    dsimp only [tensor, vectors]
    linarith only [h]
  have hsum := CoordinateCovariantHessian.sum_sq_le_covariant_add_connection
    (fun row column => partialD row (partialD column (function ∘ chart.chart.symm)) point)
    (fun row column => tensor (vectors row) (vectors column))
    (coordinateChristoffel (chart.metricInCoordinates data) point)
    (gradient (function ∘ chart.chart.symm) point) error herror hconnection hidentity
  have htensor := CoordinateCovariantHessian.tensor_coordinate_square_le tensor vectors bound hbound hvectors
  change _ ≤ 18 * bound ^ 2 * MetricContraction.normSq tensor + _
  exact hsum.trans (by nlinarith only [htensor])

theorem hessianSquare_le_intrinsic_add_gradient
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M) (function : M → ℝ)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point))
    (bound error gradientBound : ℝ) (hbound : 0 ≤ bound) (herror : 0 ≤ error)
    (hdiagonal : ∀ row, chart.metricInCoordinates data point row row ≤ bound)
    (hconnection : ∀ upper row column,
      |coordinateChristoffel (chart.metricInCoordinates data) point upper row column| ≤ error)
    (hgradient : data.tangentNorm (chart.chart.symm point)
      (data.gradient function (chart.chart.symm point)) ^ 2 ≤ gradientBound) :
    CompactFlatHessian.hessianSquare (function ∘ chart.chart.symm) point ≤
      18 * bound ^ 2 * data.intrinsicTensorNormSq (data.hessianTensor function)
        (chart.chart.symm point) + 162 * bound * error ^ 2 * gradientBound := by
  have hfirst := chart.hessianSquare_le_intrinsic_add_christoffel data function hpoint hsmooth
    bound error hbound herror hdiagonal hconnection
  have hsecond := chart.coordinate_gradient_norm_sq_le data function hpoint
    (hsmooth.mdifferentiableAt (by norm_num)) bound hbound hdiagonal
  have hthird := mul_le_mul_of_nonneg_left hgradient (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbound)
  have hfourth := mul_le_mul_of_nonneg_left (hsecond.trans hthird)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 54) (sq_nonneg error))
  nlinarith only [hfirst, hfourth]

end SmoothCoordinateChart

end

end JSPPenrose
