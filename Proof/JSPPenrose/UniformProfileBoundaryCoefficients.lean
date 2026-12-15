module

public import JSPPenrose.ProfileC1BoundaryCoefficients
public import JSPPenrose.ProfileC1ChartCoefficients
public import JSPPenrose.UniformPrescribedExtension

/-! Physical and artificial boundary geometry supplies common coefficient bounds before the prescribed field. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Matrix Metric Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise
open NeumannReflection

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem BoundaryScalarPatch.exists_uniform_profile_boundary_coefficients
    {data : SmoothInitialData M} (patch : BoundaryScalarPatch data)
    (region : Set M) (radius : ℝ) (hradius : 0 < radius) (hpatch : radius < patch.radius)
    (hinside : patch.coordinates.parametrization ''
      (closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) ⊆ region)
    (hinterior : patch.coordinates.parametrization '' openUpperHalfBall (0 : SpatialIndex) patch.base radius ⊆
      interior region)
    (valueBound gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound) :
    ∃ matrix : TensorField, ∃ density : SpatialPoint → ℝ,
      (∀ point ∈ closedBall patch.base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix point = (patch.regularityMetric point)⁻¹ ∧
        density point = Real.sqrt (patch.regularityMetric point).det) ∧
      Continuous density ∧
      ∃ ellipticity > (0 : ℝ), ∃ densityLower > (0 : ℝ), ∃ densityUpper ≥ (0 : ℝ),
      ∃ matrixBound ≥ (0 : ℝ), ∃ matrixLip ≥ (0 : ℝ), ∃ densityLip ≥ (0 : ℝ),
      ∃ prescribedLip ≥ (0 : ℝ),
        (∀ point, 0 ≤ point (0 : SpatialIndex) → (matrix point).PosDef) ∧
        (∀ point, 0 ≤ point (0 : SpatialIndex) → ∀ vector : SpatialPoint,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) ∧
        (∀ point, 0 ≤ point (0 : SpatialIndex) → ∀ row column,
          |matrix point row column| ≤ matrixBound) ∧
        (∀ row column, ∀ first, 0 ≤ first (0 : SpatialIndex) →
          ∀ second, 0 ≤ second (0 : SpatialIndex) →
            |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖) ∧
        (∀ row column, ¬(row = 0 ↔ column = 0) → ∀ point,
          point (0 : SpatialIndex) = 0 → matrix point row column = 0) ∧
        (∀ point, densityLower ≤ density point ∧ |density point| ≤ densityUpper) ∧
        (∀ first second, |density first - density second| ≤ densityLip * ‖first - second‖) ∧
        ∀ (prescribed : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed →
        (∀ point ∈ region, |prescribed point| ≤ valueBound) →
        (∀ point ∈ region, data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound) →
        ∃ prescribedExtension : SpatialPoint → ℝ, Continuous prescribedExtension ∧
          (∀ point ∈ closedBall patch.base (radius / 2) ∩ closedUpperHalfSpace (0 : SpatialIndex),
            prescribedExtension point = prescribed (patch.coordinates.parametrization point)) ∧
          (∀ point, |prescribedExtension point| ≤ valueBound) ∧
          ∀ first second, |prescribedExtension first - prescribedExtension second| ≤
            prescribedLip * ‖first - second‖ := by
  obtain ⟨matrix, density, _unusedPrescribed, hagree, hdensityContinuous, _unusedContinuous,
    ellipticity, hellipticity, densityLower, hdensityLower, densityUpper, hdensityUpper,
    matrixBound, hmatrixBound, matrixLip, hmatrixLip, densityLip, hdensityLip,
    _unusedLip, _unusedLipNonneg, hpositive, hcoercive, hentries, hmatrixDistance, hmixed,
    hdensityBounds, hdensityDistance, _unusedDistance⟩ :=
      patch.exists_C1_profile_boundary_coefficients radius hradius hpatch
        (fun _ => (0 : ℝ)) contMDiff_const
  let prescribedLip := gradientBound / Real.sqrt ellipticity
  have hprescribedLip : 0 ≤ prescribedLip := div_nonneg hgradientBound (Real.sqrt_nonneg _)
  refine ⟨matrix, density, fun point hp => ⟨(hagree point hp).1, (hagree point hp).2.1⟩,
    hdensityContinuous, ellipticity, hellipticity, densityLower, hdensityLower,
    densityUpper, hdensityUpper, matrixBound, hmatrixBound, matrixLip, hmatrixLip,
    densityLip, hdensityLip, prescribedLip, hprescribedLip,
    hpositive, hcoercive, hentries, hmatrixDistance, hmixed, hdensityBounds, hdensityDistance, ?_⟩
  intro prescribed hprescribed hvalue hgradient
  have hactualCoercive (point : SpatialPoint)
      (hp : point ∈ openUpperHalfBall (0 : SpatialIndex) patch.base radius) (vector : SpatialPoint) :
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coordinatePrincipal patch.regularityMetric point vector) vector := by
    have h := hcoercive point hp.2.le vector
    rw [(hagree point ⟨ball_subset_closedBall hp.1, (show 0 < point (0 : SpatialIndex) from hp.2).le⟩).1] at h
    simpa only [coordinatePrincipal, real_inner_comm] using h
  have hcoordinateLip := patch.prescribed_lipschitzOn_closed_halfBall region radius (radius / 2)
    hpatch (by linarith) hinterior ellipticity hellipticity hactualCoercive
    gradientBound hgradientBound prescribed hprescribed hgradient
  obtain ⟨extension, hextension, hequal, hbound, hlipschitz⟩ :=
    exists_uniform_prescribed_halfBall_extension 0 patch.base patch.base_normal (radius / 2)
      (by positivity) valueBound prescribedLip hprescribedLip
      (prescribed ∘ patch.coordinates.parametrization) hcoordinateLip (by
        intro point hp
        exact hvalue _ (hinside (mem_image_of_mem _
          ⟨closedBall_subset_closedBall (by linarith) hp.1, hp.2⟩)))
  exact ⟨extension, hextension, fun point hp => hequal hp, hbound, hlipschitz⟩

theorem SmoothCoordinateChart.exists_uniform_profile_dirichlet_coefficients
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region : Set M) (radius : ℝ) (hradius : 0 < radius)
    (htarget : closedBall (0 : SpatialPoint) radius ⊆ chart.chart.target)
    (hface : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ closedBall (0 : SpatialPoint) radius, point (0 : SpatialIndex) = 0 →
        (chart.metricInCoordinates data point)⁻¹ row column = 0)
    (hinside : chart.chart.symm ''
      (closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex)) ⊆ region)
    (hinterior : chart.chart.symm '' openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius ⊆
      interior region)
    (valueBound gradientBound : ℝ) (hgradientBound : 0 ≤ gradientBound) :
    ∃ matrix : TensorField, ∃ density : SpatialPoint → ℝ,
      (∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        matrix point = (chart.metricInCoordinates data point)⁻¹ ∧
        density point = Real.sqrt (chart.metricInCoordinates data point).det) ∧
      Continuous density ∧
      ∃ ellipticity > (0 : ℝ), ∃ densityLower > (0 : ℝ), ∃ densityUpper ≥ (0 : ℝ),
      ∃ matrixBound ≥ (0 : ℝ), ∃ matrixLip ≥ (0 : ℝ), ∃ densityLip ≥ (0 : ℝ),
      ∃ prescribedLip ≥ (0 : ℝ),
        (∀ point, 0 ≤ point (0 : SpatialIndex) → (matrix point).PosDef) ∧
        (∀ point, 0 ≤ point (0 : SpatialIndex) → ∀ vector : SpatialPoint,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector (Elliptic.matrixCLM (matrix point) vector)) ∧
        (∀ point, 0 ≤ point (0 : SpatialIndex) → ∀ row column,
          |matrix point row column| ≤ matrixBound) ∧
        (∀ row column, ∀ first, 0 ≤ first (0 : SpatialIndex) →
          ∀ second, 0 ≤ second (0 : SpatialIndex) →
            |matrix first row column - matrix second row column| ≤ matrixLip * ‖first - second‖) ∧
        (∀ row column, ¬(row = 0 ↔ column = 0) → ∀ point,
          point (0 : SpatialIndex) = 0 → matrix point row column = 0) ∧
        (∀ point, densityLower ≤ density point ∧ |density point| ≤ densityUpper) ∧
        (∀ first second, |density first - density second| ≤ densityLip * ‖first - second‖) ∧
        ∀ (prescribed : M → ℝ), ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed →
        (∀ point ∈ region, |prescribed point| ≤ valueBound) →
        (∀ point ∈ region, data.tangentNorm point (data.gradientWithin region prescribed point) ≤ gradientBound) →
        ∃ prescribedExtension : SpatialPoint → ℝ, Continuous prescribedExtension ∧
          (∀ point ∈ closedBall (0 : SpatialPoint) (radius / 2) ∩ closedUpperHalfSpace (0 : SpatialIndex),
            prescribedExtension point = prescribed (chart.chart.symm point)) ∧
          (∀ point, |prescribedExtension point| ≤ valueBound) ∧
          ∀ first second, |prescribedExtension first - prescribedExtension second| ≤
            prescribedLip * ‖first - second‖ := by
  obtain ⟨matrix, density, _unusedPrescribed, hagree, hdensityContinuous, _unusedContinuous,
    ellipticity, hellipticity, densityLower, hdensityLower, densityUpper, hdensityUpper,
    matrixBound, hmatrixBound, matrixLip, hmatrixLip, densityLip, hdensityLip,
    _unusedLip, _unusedLipNonneg, hpositive, hcoercive, hentries, hmatrixDistance, hmixed,
    hdensityBounds, hdensityDistance, _unusedDistance⟩ :=
      chart.exists_C1_profile_dirichlet_coefficients data radius hradius htarget hface
        (fun _ => (0 : ℝ)) contMDiff_const
  let prescribedLip := gradientBound / Real.sqrt ellipticity
  have hprescribedLip : 0 ≤ prescribedLip := div_nonneg hgradientBound (Real.sqrt_nonneg _)
  refine ⟨matrix, density, fun point hp => ⟨(hagree point hp).1, (hagree point hp).2.1⟩,
    hdensityContinuous, ellipticity, hellipticity, densityLower, hdensityLower,
    densityUpper, hdensityUpper, matrixBound, hmatrixBound, matrixLip, hmatrixLip,
    densityLip, hdensityLip, prescribedLip, hprescribedLip,
    hpositive, hcoercive, hentries, hmatrixDistance, hmixed, hdensityBounds, hdensityDistance, ?_⟩
  intro prescribed hprescribed hvalue hgradient
  have hactualCoercive (point : SpatialPoint)
      (hp : point ∈ openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius) (vector : SpatialPoint) :
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coordinatePrincipal (chart.metricInCoordinates data) point vector) vector := by
    have h := hcoercive point hp.2.le vector
    rw [(hagree point ⟨ball_subset_closedBall hp.1, (show 0 < point (0 : SpatialIndex) from hp.2).le⟩).1] at h
    simpa only [coordinatePrincipal, real_inner_comm] using h
  have hcoordinateLip := chart.prescribed_lipschitzOn_closed_halfBall data region 0 (0 : SpatialPoint) radius (radius / 2)
    (by linarith) (fun point hp => htarget hp.1) hinterior ellipticity hellipticity hactualCoercive
    gradientBound hgradientBound prescribed hprescribed hgradient
  obtain ⟨extension, hextension, hequal, hbound, hlipschitz⟩ :=
    exists_uniform_prescribed_halfBall_extension 0 (0 : SpatialPoint) (by simp) (radius / 2)
      (by positivity) valueBound prescribedLip hprescribedLip
      (prescribed ∘ chart.chart.symm) hcoordinateLip (by
        intro point hp
        exact hvalue _ (hinside (mem_image_of_mem _
          ⟨closedBall_subset_closedBall (by linarith) hp.1, hp.2⟩)))
  exact ⟨extension, hextension, fun point hp => hequal hp, hbound, hlipschitz⟩

end

end JSPPenrose
