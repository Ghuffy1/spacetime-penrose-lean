module

public import JSPPenrose.IntrinsicStrongMaximum

/-!
Coordinate expressions and local bounds for an intrinsic drift vector
field. A continuous scalar bound on its metric norm supplies the bounded
coordinate coefficients required by the strong maximum principle.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set InnerProductSpace
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def SmoothInitialData.driftLaplacian (data : SmoothInitialData M)
    (vector : SpatialVectorField M) (function : M → ℝ) (point : M) : ℝ :=
  data.laplacian function point + mvfderiv (I := 𝓡∂ 3) function point (vector point)

namespace SmoothCoordinateChart

def vectorInCoordinates (coordinateChart : SmoothCoordinateChart M)
    (vector : SpatialVectorField M) (point : SpatialPoint) : SpatialPoint :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) coordinateChart.chart
    (coordinateChart.chart.symm point) (vector (coordinateChart.chart.symm point))

theorem inverseDifferential_vectorInCoordinates (coordinateChart : SmoothCoordinateChart M)
    (vector : SpatialVectorField M) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target) :
    coordinateChart.inverseDifferential point (coordinateChart.vectorInCoordinates vector point) =
      vector (coordinateChart.chart.symm point) := by
  have h := congrArg (fun derivative => derivative (vector (coordinateChart.chart.symm point)))
    (coordinateChart.chart_differentiable.symm_comp_deriv (coordinateChart.chart.map_target hpoint))
  rw [coordinateChart.chart.right_inv hpoint] at h
  exact h

theorem metric_pairing_inverseDifferential (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (point : SpatialPoint) (first second : SpatialPoint) :
    data.metric.inner (coordinateChart.chart.symm point)
        (coordinateChart.inverseDifferential point first)
        (coordinateChart.inverseDifferential point second) =
      ⟪first, Elliptic.matrixCLM (coordinateChart.metricInCoordinates data point) second⟫ := by
  have hexpand (vector : SpatialPoint) :
      vector = ∑ i, vector i • spatialDirection i := by
    ext i
    simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hexpand first, hexpand second]
  rw [Matrix.inner_toEuclideanCLM]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change second j * (first i * coordinateChart.metricInCoordinates data point i j) = _
  ring

theorem vectorInCoordinates_norm_sq (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (vector : SpatialVectorField M)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    data.tangentNorm (coordinateChart.chart.symm point) (vector (coordinateChart.chart.symm point)) ^ 2 =
      ⟪coordinateChart.vectorInCoordinates vector point,
        Elliptic.matrixCLM (coordinateChart.metricInCoordinates data point)
          (coordinateChart.vectorInCoordinates vector point)⟫ := by
  rw [data.tangentNorm_sq, ← coordinateChart.inverseDifferential_vectorInCoordinates vector hpoint]
  exact coordinateChart.metric_pairing_inverseDifferential data point _ _

theorem metric_uniformlyElliptic_on_compact (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ coordinateChart.chart.target) :
    ∃ ellipticity > 0, Elliptic.IsUniformlyElliptic
      (fun point => Elliptic.matrixCLM (coordinateChart.metricInCoordinates data point))
      region ellipticity := by
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor →
      SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  apply Elliptic.exists_uniformlyElliptic_on_compact _ region hcompact hnonempty
    (hlinear.comp_continuousOn (fun point hpoint =>
      (coordinateChart.metricInCoordinates_contDiffAt data (hregion hpoint)).continuousAt.continuousWithinAt))
  · intro point hpoint
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (coordinateChart.metricInCoordinates_posDef data (hregion hpoint)).isHermitian
  · intro point hpoint vector hvector
    rw [real_inner_comm]
    change 0 < ⟪vector,
      Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)
        (coordinateChart.metricInCoordinates data point) vector⟫
    rw [Matrix.inner_toEuclideanCLM]
    apply (coordinateChart.metricInCoordinates_posDef data (hregion hpoint)).dotProduct_mulVec_pos
    intro hzero
    apply hvector
    ext i
    exact congrFun hzero i

theorem vectorInCoordinates_bounded_on_compact (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ coordinateChart.chart.target) :
    ∃ coefficientBound ≥ 0, ∀ point ∈ region,
      ‖coordinateChart.vectorInCoordinates vector point‖ ≤ coefficientBound := by
  obtain ⟨ellipticity, hpositive, helliptic⟩ :=
    coordinateChart.metric_uniformlyElliptic_on_compact data region hcompact hnonempty hregion
  have hcontinuous : ContinuousOn (bound ∘ coordinateChart.chart.symm) region :=
    (hboundContinuous.comp_continuousOn coordinateChart.chart.continuousOn_symm).mono hregion
  obtain ⟨upper, hupper⟩ := (hcompact.image_of_continuousOn hcontinuous).bddAbove
  let positiveBound : ℝ := max upper 0 + 1
  have hpositiveBound : 0 < positiveBound := by
    dsimp only [positiveBound]
    linarith [le_max_right upper 0]
  have hsqrt : 0 < Real.sqrt ellipticity := Real.sqrt_pos.mpr hpositive
  refine ⟨positiveBound / Real.sqrt ellipticity, by positivity, ?_⟩
  intro point hpoint
  have hnormBound : data.tangentNorm (coordinateChart.chart.symm point)
      (vector (coordinateChart.chart.symm point)) ≤ positiveBound :=
    (hbound _).trans ((hupper ⟨point, hpoint, rfl⟩).trans (by
      dsimp only [positiveBound]
      linarith [le_max_left upper 0]))
  have hcoercive := helliptic.coercive point hpoint
    (coordinateChart.vectorInCoordinates vector point)
  rw [real_inner_comm,
    ← coordinateChart.vectorInCoordinates_norm_sq data vector (hregion hpoint)] at hcoercive
  have hnormNonnegative := data.tangentNorm_nonneg (coordinateChart.chart.symm point)
    (vector (coordinateChart.chart.symm point))
  have hsquare : (Real.sqrt ellipticity * ‖coordinateChart.vectorInCoordinates vector point‖) ^ 2 ≤
      positiveBound ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpositive.le]
    exact hcoercive.trans ((sq_le_sq₀ hnormNonnegative hpositiveBound.le).mpr hnormBound)
  apply (le_div_iff₀ hsqrt).mpr
  rw [mul_comm]
  exact (sq_le_sq₀ (mul_nonneg hsqrt.le (norm_nonneg _)) hpositiveBound.le).mp hsquare

theorem scalar_derivative_vectorInCoordinates (coordinateChart : SmoothCoordinateChart M)
    (function : M → ℝ) (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (vector : SpatialVectorField M) {point : SpatialPoint}
    (hpoint : point ∈ coordinateChart.chart.target) :
    fderiv ℝ (function ∘ coordinateChart.chart.symm) point
        (coordinateChart.vectorInCoordinates vector point) =
      mvfderiv (I := 𝓡∂ 3) function (coordinateChart.chart.symm point)
        (vector (coordinateChart.chart.symm point)) := by
  have h := mvfderiv_comp_apply point (hsmooth.mdifferentiableAt (by simp))
    (coordinateChart.chart_differentiable.mdifferentiableAt_symm hpoint)
    (coordinateChart.vectorInCoordinates vector point)
  rw [mvfderiv_eq_fderiv] at h
  change fderiv ℝ (function ∘ coordinateChart.chart.symm) point
      (coordinateChart.vectorInCoordinates vector point) =
    mvfderiv (I := 𝓡∂ 3) function (coordinateChart.chart.symm point)
      (coordinateChart.inverseDifferential point (coordinateChart.vectorInCoordinates vector point)) at h
  rwa [coordinateChart.inverseDifferential_vectorInCoordinates vector hpoint] at h

theorem driftLaplacian_eq_ellipticOperator (coordinateChart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (vector : SpatialVectorField M)
    {point : SpatialPoint} (hpoint : point ∈ coordinateChart.chart.target) :
    Elliptic.nondivOperator (coordinatePrincipal (coordinateChart.metricInCoordinates data))
        (fun other => coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) other -
          coordinateChart.vectorInCoordinates vector other) (fun _ => 0)
        (function ∘ coordinateChart.chart.symm) point =
      -data.driftLaplacian vector function (coordinateChart.chart.symm point) := by
  rw [coordinateLaplacian_eq_ellipticOperator _ _ _ _
    ((coordinateChart.scalar_contDiffAt function hsmooth hpoint).of_le (by simp)),
    ← coordinateChart.laplacian_eq_coordinates data function hsmooth hpoint,
    coordinateChart.scalar_derivative_vectorInCoordinates function hsmooth vector hpoint]
  simp only [SmoothInitialData.driftLaplacian]
  ring

end SmoothCoordinateChart

end

end JSPPenrose
