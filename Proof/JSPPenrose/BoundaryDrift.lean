module

public import JSPPenrose.BoundaryCoordinateOperator

/-!
Compact boundary-chart regions give uniform bounds for the principal
coefficient, the connection drift and any additional intrinsic drift
whose metric norm has a continuous bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryPoint

noncomputable section

open Bundle Filter Manifold Set InnerProductSpace
open scoped BigOperators Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def vectorInBoundaryCoordinates (center : BoundaryPoint M) (vector : SpatialVectorField M) :
    SpatialPoint → SpatialPoint :=
  (interiorSmoothCoordinateChart center.val).vectorInCoordinates vector

theorem inverseWithin_vectorInBoundaryCoordinates (center : BoundaryPoint M)
    (vector : SpatialVectorField M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    inverseDifferentialWithin center point (vectorInBoundaryCoordinates center vector point) =
      vector ((extChartAt (𝓡∂ 3) center.val).symm point) := by
  exact congrArg (fun derivative =>
    derivative (vector ((extChartAt (𝓡∂ 3) center.val).symm point)))
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt hpoint)

theorem metric_pairing_inverseWithin (center : BoundaryPoint M) (data : SmoothInitialData M)
    (point first second : SpatialPoint) :
    data.metric.inner ((extChartAt (𝓡∂ 3) center.val).symm point)
        (inverseDifferentialWithin center point first) (inverseDifferentialWithin center point second) =
      ⟪first, Elliptic.matrixCLM (metricInBoundaryCoordinates center data point) second⟫ := by
  have hexpand (vector : SpatialPoint) : vector = ∑ i, vector i • spatialDirection i := by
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
  change second j * (first i * metricInBoundaryCoordinates center data point i j) = _
  ring

theorem vectorInBoundaryCoordinates_norm_sq (center : BoundaryPoint M)
    (data : SmoothInitialData M) (vector : SpatialVectorField M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target) :
    data.tangentNorm ((extChartAt (𝓡∂ 3) center.val).symm point)
        (vector ((extChartAt (𝓡∂ 3) center.val).symm point)) ^ 2 =
      ⟪vectorInBoundaryCoordinates center vector point,
        Elliptic.matrixCLM (metricInBoundaryCoordinates center data point)
          (vectorInBoundaryCoordinates center vector point)⟫ := by
  rw [data.tangentNorm_sq, ← inverseWithin_vectorInBoundaryCoordinates center vector hpoint]
  exact metric_pairing_inverseWithin center data point _ _

theorem metric_uniformlyElliptic_on_compact (center : BoundaryPoint M)
    (data : SmoothInitialData M) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ (extChartAt (𝓡∂ 3) center.val).target) :
    ∃ ellipticity > 0, Elliptic.IsUniformlyElliptic
      (fun point => Elliptic.matrixCLM (metricInBoundaryCoordinates center data point))
      region ellipticity := by
  have hlinear : Continuous (Elliptic.matrixCLM : CovariantTensor →
      SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  apply Elliptic.exists_uniformlyElliptic_on_compact _ region hcompact hnonempty
    (hlinear.comp_continuousOn ((metricInBoundaryCoordinates_continuousOn center data).mono hregion))
  · intro point hpoint
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (metricInBoundaryCoordinates_posDef center data (hregion hpoint)).isHermitian
  · intro point hpoint vector hvector
    rw [real_inner_comm]
    change 0 < ⟪vector,
      Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)
        (metricInBoundaryCoordinates center data point) vector⟫
    rw [Matrix.inner_toEuclideanCLM]
    apply (metricInBoundaryCoordinates_posDef center data (hregion hpoint)).dotProduct_mulVec_pos
    intro hzero
    apply hvector
    ext i
    exact congrFun hzero i

theorem vectorInBoundaryCoordinates_bounded_on_compact (center : BoundaryPoint M)
    (data : SmoothInitialData M) (vector : SpatialVectorField M) (bound : M → ℝ)
    (hboundContinuous : Continuous bound)
    (hbound : ∀ point, data.tangentNorm point (vector point) ≤ bound point)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ (extChartAt (𝓡∂ 3) center.val).target) :
    ∃ coefficientBound ≥ 0, ∀ point ∈ region,
      ‖vectorInBoundaryCoordinates center vector point‖ ≤ coefficientBound := by
  obtain ⟨ellipticity, hpositive, helliptic⟩ :=
    metric_uniformlyElliptic_on_compact center data region hcompact hnonempty hregion
  have hcontinuous : ContinuousOn (bound ∘ (extChartAt (𝓡∂ 3) center.val).symm) region :=
    (hboundContinuous.comp_continuousOn
      (contMDiffOn_extChartAt_symm (I := 𝓡∂ 3) (n := ∞) center.val).continuousOn).mono hregion
  obtain ⟨upper, hupper⟩ := (hcompact.image_of_continuousOn hcontinuous).bddAbove
  let positiveBound : ℝ := max upper 0 + 1
  have hpositiveBound : 0 < positiveBound := by
    dsimp only [positiveBound]
    linarith [le_max_right upper 0]
  have hsqrt : 0 < Real.sqrt ellipticity := Real.sqrt_pos.mpr hpositive
  refine ⟨positiveBound / Real.sqrt ellipticity, by positivity, ?_⟩
  intro point hpoint
  have hnormBound : data.tangentNorm ((extChartAt (𝓡∂ 3) center.val).symm point)
      (vector ((extChartAt (𝓡∂ 3) center.val).symm point)) ≤ positiveBound :=
    (hbound _).trans ((hupper ⟨point, hpoint, rfl⟩).trans (by
      dsimp only [positiveBound]
      linarith [le_max_left upper 0]))
  have hcoercive := helliptic.coercive point hpoint (vectorInBoundaryCoordinates center vector point)
  rw [real_inner_comm, ← vectorInBoundaryCoordinates_norm_sq center data vector (hregion hpoint)] at hcoercive
  have hnormNonnegative := data.tangentNorm_nonneg ((extChartAt (𝓡∂ 3) center.val).symm point)
    (vector ((extChartAt (𝓡∂ 3) center.val).symm point))
  have hsquare : (Real.sqrt ellipticity * ‖vectorInBoundaryCoordinates center vector point‖) ^ 2 ≤
      positiveBound ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpositive.le]
    exact hcoercive.trans ((sq_le_sq₀ hnormNonnegative hpositiveBound.le).mpr hnormBound)
  apply (le_div_iff₀ hsqrt).mpr
  rw [mul_comm]
  exact (sq_le_sq₀ (mul_nonneg hsqrt.le (norm_nonneg _)) hpositiveBound.le).mp hsquare

theorem mem_interior_target (center : BoundaryPoint M) {point : SpatialPoint}
    (hpoint : point ∈ (extChartAt (𝓡∂ 3) center.val).target)
    (hinterior : point ∈ interior (range (𝓡∂ 3))) :
    point ∈ (interiorSmoothCoordinateChart center.val).chart.target := by
  have htarget := (extChartAt_target_eventuallyEqSet_of_mem hpoint).symm.mem_interior hinterior
  simpa only [interiorSmoothCoordinateChart, interiorEuclideanChart_target] using htarget

theorem driftLaplacian_eq_boundaryOperator (center : BoundaryPoint M)
    (data : SmoothInitialData M) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function) (vector : SpatialVectorField M)
    {point : SpatialPoint} (hpoint : point ∈ (interiorSmoothCoordinateChart center.val).chart.target) :
    Elliptic.nondivOperator (coordinatePrincipal (metricInBoundaryCoordinates center data))
        (fun other => coordinateLaplacianDriftWithin (metricInBoundaryCoordinates center data)
            (extChartAt (𝓡∂ 3) center.val).target other - vectorInBoundaryCoordinates center vector other)
        (fun _ => 0) (function ∘ (extChartAt (𝓡∂ 3) center.val).symm) point =
      -data.driftLaplacian vector function ((extChartAt (𝓡∂ 3) center.val).symm point) := by
  let coordinateChart := interiorSmoothCoordinateChart center.val
  have hneighborhood : (extChartAt (𝓡∂ 3) center.val).target ∈ 𝓝 point := by
    apply mem_of_superset (coordinateChart.chart.open_target.mem_nhds hpoint)
    intro other hother
    apply interior_subset
    simpa only [coordinateChart, interiorSmoothCoordinateChart, interiorEuclideanChart_target] using hother
  have hmetric : metricInBoundaryCoordinates center data =ᶠ[𝓝 point]
      coordinateChart.metricInCoordinates data := by
    filter_upwards [coordinateChart.chart.open_target.mem_nhds hpoint] with other hother
    exact metricInBoundaryCoordinates_eq_interior center data hother
  have hprincipal : coordinatePrincipal (metricInBoundaryCoordinates center data) point =
      coordinatePrincipal (coordinateChart.metricInCoordinates data) point :=
    congrArg (fun matrix => Elliptic.matrixCLM matrix⁻¹) hmetric.eq_of_nhds
  have hdrift : coordinateLaplacianDriftWithin (metricInBoundaryCoordinates center data)
      (extChartAt (𝓡∂ 3) center.val).target point =
      coordinateLaplacianDrift (coordinateChart.metricInCoordinates data) point :=
    (coordinateLaplacianDriftWithin_eq hneighborhood _).trans (coordinateLaplacianDrift_congr hmetric)
  unfold Elliptic.nondivOperator
  dsimp only
  rw [hprincipal, hdrift]
  exact coordinateChart.driftLaplacian_eq_ellipticOperator data function hsmooth vector hpoint

theorem exists_elliptic_bounds_on_compact (center : BoundaryPoint M)
    (data : SmoothInitialData M) (region : Set SpatialPoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hregion : region ⊆ (extChartAt (𝓡∂ 3) center.val).target) :
    ∃ ellipticity > 0, ∃ traceBound driftBound : ℝ,
      Elliptic.IsUniformlyElliptic (coordinatePrincipal (metricInBoundaryCoordinates center data))
        region ellipticity ∧
      (∀ point ∈ region, LinearMap.trace ℝ SpatialPoint
        (coordinatePrincipal (metricInBoundaryCoordinates center data) point :
          SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ traceBound) ∧
      ∀ point ∈ region, ‖coordinateLaplacianDriftWithin (metricInBoundaryCoordinates center data)
        (extChartAt (𝓡∂ 3) center.val).target point‖ ≤ driftBound := by
  obtain ⟨ellipticity, hpositive, helliptic⟩ :=
    principal_uniformlyElliptic_on_compact center data region hcompact hnonempty hregion
  have hinverse := tensorInverse_continuousOn
    (metricInBoundaryCoordinates_continuousOn center data)
    (fun point hpoint => (metricInBoundaryCoordinates_posDef center data hpoint).det_pos.ne')
  have htrace : ContinuousOn (fun point => LinearMap.trace ℝ SpatialPoint
      (coordinatePrincipal (metricInBoundaryCoordinates center data) point :
        SpatialPoint →ₗ[ℝ] SpatialPoint)) region := by
    simp_rw [trace_coordinatePrincipal]
    apply continuousOn_finsetSum
    intro i _
    exact ((continuousOn_pi.mp (continuousOn_pi.mp hinverse i) i)).mono hregion
  have hdrift : ContinuousOn (fun point =>
      ‖coordinateLaplacianDriftWithin (metricInBoundaryCoordinates center data)
        (extChartAt (𝓡∂ 3) center.val).target point‖) region :=
    (coordinateLaplacianDriftWithin_continuousOn
      (metricInBoundaryCoordinates_contDiffOn center data)
      (uniqueDiffOn_extChartAt_target center.val)
      (fun point hpoint => (metricInBoundaryCoordinates_posDef center data hpoint).det_pos.ne')).norm.mono hregion
  obtain ⟨traceBound, htraceBound⟩ := (hcompact.image_of_continuousOn htrace).bddAbove
  obtain ⟨driftBound, hdriftBound⟩ := (hcompact.image_of_continuousOn hdrift).bddAbove
  exact ⟨ellipticity, hpositive, traceBound, driftBound, helliptic,
    fun point hpoint => htraceBound ⟨point, hpoint, rfl⟩,
    fun point hpoint => hdriftBound ⟨point, hpoint, rfl⟩⟩

end

end JSPPenrose.BoundaryPoint
