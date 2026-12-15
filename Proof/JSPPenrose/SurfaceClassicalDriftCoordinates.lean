import JSPPenrose.SurfaceEllipticExtension
import JSPPenrose.SurfaceVectorDivergenceCoordinates
import JSPPenrose.EllipticStrongMaximum

/-!
The classical scalar drift operator in genuine surface coordinates.
Positive definiteness and smoothness supply its local ellipticity and bounds.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceCalculus

noncomputable section

open Filter Matrix Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

theorem matrixCLM_apply (matrix : MetricMatrix) (vector : SurfacePoint) (index : Fin 2) :
    matrixCLM matrix vector index = ∑ column, matrix index column * vector column := rfl

theorem matrixCLM_direction (matrix : MetricMatrix) (index : Fin 2) :
    matrixCLM matrix (direction index) = ∑ row, matrix row index • direction row := by
  ext column
  fin_cases column <;> simp [matrixCLM_apply,direction,PiLp.single_apply]

theorem traceHessian_matrixCLM (matrix : MetricMatrix) (function : SurfacePoint → ℝ)
    (point : SurfacePoint) :
    Elliptic.traceHessian (matrixCLM matrix) function point =
      ∑ first, ∑ second, matrix first second *
        fderiv ℝ (fderiv ℝ function) point (direction first) (direction second) := by
  rw [Elliptic.traceHessian_eq_sum (EuclideanSpace.basisFun (Fin 2) ℝ), Finset.sum_comm]
  refine Finset.sum_congr rfl fun index _ => ?_
  simp only [EuclideanSpace.basisFun_apply]
  change fderiv ℝ (fderiv ℝ function) point (matrixCLM matrix (direction index))
    (direction index) = _
  simp only [matrixCLM_direction, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

theorem classical_secondPartial_eq_fderiv_fderiv {function : SurfacePoint → ℝ} {point : SurfacePoint}
    (hfunction : ContDiffAt ℝ 2 function point) (first second : Fin 2) :
    partialDerivative first (partialDerivative second function) point =
      fderiv ℝ (fderiv ℝ function) point (direction first) (direction second) := by
  have hderivative : DifferentiableAt ℝ (fderiv ℝ function) point :=
    (hfunction.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  unfold partialDerivative
  rw [fderiv_clm_apply hderivative (differentiableAt_const _)]
  simp

theorem fderiv_eq_sum_partial (function : SurfacePoint → ℝ) (point vector : SurfacePoint) :
    fderiv ℝ function point vector = ∑ index, vector index * partialDerivative index function point := by
  have hexpand : vector = ∑ index, vector index • direction index := by
    ext index
    fin_cases index <;> simp [direction]
  conv_lhs => rw [hexpand]
  simp [partialDerivative, map_smul, smul_eq_mul]

def coordinatePrincipal (metric : MetricField) (point : SurfacePoint) : SurfacePoint →L[ℝ] SurfacePoint :=
  matrixCLM ((metric point)⁻¹)

def coordinateLaplacianDrift (metric : MetricField) (point : SurfacePoint) : SurfacePoint :=
  WithLp.toLp 2 (fun upper => ∑ first, ∑ second,
    (metric point)⁻¹ first second * coordinateChristoffel metric point upper first second)

theorem coordinateLaplacian_nondivergence (metric : MetricField)
    (drift : SurfacePoint → SurfacePoint) (zeroth function : SurfacePoint → ℝ) (point : SurfacePoint)
    (hfunction : ContDiffAt ℝ 2 function point) :
    Elliptic.nondivOperator (coordinatePrincipal metric)
        (fun other => coordinateLaplacianDrift metric other + drift other) zeroth function point =
      -coordinateLaplacian metric function point + fderiv ℝ function point (drift point) +
        zeroth point * function point := by
  rw [Elliptic.nondivOperator, coordinatePrincipal, traceHessian_matrixCLM]
  simp_rw [← classical_secondPartial_eq_fderiv_fderiv hfunction]
  rw [map_add, fderiv_eq_sum_partial function point (coordinateLaplacianDrift metric point)]
  simp only [coordinateLaplacianDrift, coordinateLaplacian, coordinateHessian,
    mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  have hsum : (∑ upper, ∑ first, ∑ second, (metric point)⁻¹ first second *
      coordinateChristoffel metric point upper first second * partialDerivative upper function point) =
      ∑ first, ∑ second, ∑ upper, (metric point)⁻¹ first second *
        coordinateChristoffel metric point upper first second * partialDerivative upper function point := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro first _
    rw [Finset.sum_comm]
  simp_rw [mul_assoc] at hsum ⊢
  rw [hsum]
  ring

theorem classical_coordinateChristoffel_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0)
    (upper first second : Fin 2) :
    ContDiffAt ℝ ∞ (fun other => coordinateChristoffel metric other upper first second) point := by
  have hinverse := inverse_contDiffAt hmetric hdet
  have hentry (row column : Fin 2) : ContDiffAt ℝ ∞ (fun other => metric other row column) point :=
    (entryMap row column).contDiff.contDiffAt.comp point hmetric
  have hpartial (index row column : Fin 2) :
      ContDiffAt ℝ ∞ (partialDerivative index (fun other => metric other row column)) point :=
    ((hentry row column).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  unfold coordinateChristoffel
  apply ContDiffAt.div_const
  apply ContDiffAt.sum
  intro lower _
  exact ((entryMap upper lower).contDiff.contDiffAt.comp point hinverse).mul
    (((hpartial first lower second).add (hpartial second first lower)).sub
      (hpartial lower first second))

theorem coordinateLaplacianDrift_contDiffAt {metric : MetricField} {point : SurfacePoint}
    (hmetric : ContDiffAt ℝ ∞ metric point) (hdet : (metric point).det ≠ 0) :
    ContDiffAt ℝ ∞ (coordinateLaplacianDrift metric) point := by
  have hinverse := inverse_contDiffAt hmetric hdet
  have hcomponents : ContDiffAt ℝ ∞
      (fun other upper => ∑ first, ∑ second, (metric other)⁻¹ first second *
        coordinateChristoffel metric other upper first second) point := by
    apply contDiffAt_pi.mpr
    intro upper
    apply ContDiffAt.sum
    intro first _
    apply ContDiffAt.sum
    intro second _
    exact ((entryMap first second).contDiff.contDiffAt.comp point hinverse).mul
      (classical_coordinateChristoffel_contDiffAt hmetric hdet upper first second)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp
    point hcomponents

theorem trace_coordinatePrincipal (metric : MetricField) (point : SurfacePoint) :
    LinearMap.trace ℝ SurfacePoint (coordinatePrincipal metric point : SurfacePoint →ₗ[ℝ] SurfacePoint) =
      ∑ index, (metric point)⁻¹ index index := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  apply Finset.sum_congr rfl
  intro index _
  simp [coordinatePrincipal, EuclideanSpace.inner_single_left, matrixCLM_apply, PiLp.single_apply]

theorem exists_classical_bounds_on_compact (metric : MetricField) (region : Set SurfacePoint)
    (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hmetric : ∀ point ∈ region, ContDiffAt ℝ ∞ metric point)
    (hpositive : ∀ point ∈ region, (metric point).PosDef)
    (drift : SurfacePoint → SurfacePoint) (zeroth : SurfacePoint → ℝ)
    (hdrift : ContinuousOn drift region) (hzeroth : ContinuousOn zeroth region) :
    ∃ ellipticity > 0, ∃ traceBound driftBound zerothBound : ℝ,
      Elliptic.IsUniformlyElliptic (coordinatePrincipal metric) region ellipticity ∧
      (∀ point ∈ region, LinearMap.trace ℝ SurfacePoint
        (coordinatePrincipal metric point : SurfacePoint →ₗ[ℝ] SurfacePoint) ≤ traceBound) ∧
      (∀ point ∈ region, ‖coordinateLaplacianDrift metric point + drift point‖ ≤ driftBound) ∧
      ∀ point ∈ region, zeroth point ≤ zerothBound := by
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) region :=
    fun point hpoint => (inverse_contDiffAt (hmetric point hpoint)
      (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  have hlinear : Continuous (matrixCLM : MetricMatrix → SurfacePoint →L[ℝ] SurfacePoint) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨ellipticity, hellipticity, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (coordinatePrincipal metric) region hcompact hnonempty (hlinear.comp_continuousOn hinverse)
    (fun point hpoint => Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (Matrix.posDef_inv_iff.mpr (hpositive point hpoint)).isHermitian) (by
      intro point hpoint vector hvector
      rw [real_inner_comm]
      change 0 < inner ℝ vector (Matrix.toEuclideanCLM (n:=Fin 2) (𝕜:=ℝ) ((metric point)⁻¹) vector)
      rw [Matrix.inner_toEuclideanCLM]
      apply (Matrix.posDef_inv_iff.mpr (hpositive point hpoint)).dotProduct_mulVec_pos
      intro hzero
      apply hvector
      ext index
      exact congrFun hzero index)
  have htrace : ContinuousOn (fun point => LinearMap.trace ℝ SurfacePoint
      (coordinatePrincipal metric point : SurfacePoint →ₗ[ℝ] SurfacePoint)) region := by
    simp_rw [trace_coordinatePrincipal]
    intro point hpoint
    have hinversePoint := inverse_contDiffAt (hmetric point hpoint) (hpositive point hpoint).det_pos.ne'
    exact (ContDiffAt.sum fun index _ =>
      (entryMap index index).contDiff.contDiffAt.comp point hinversePoint).continuousAt.continuousWithinAt
  have hconnection : ContinuousOn (coordinateLaplacianDrift metric) region :=
    fun point hpoint => (coordinateLaplacianDrift_contDiffAt
      (hmetric point hpoint) (hpositive point hpoint).det_pos.ne').continuousAt.continuousWithinAt
  obtain ⟨traceBound, htraceBound⟩ := (hcompact.image_of_continuousOn htrace).bddAbove
  obtain ⟨driftBound, hdriftBound⟩ :=
    (hcompact.image_of_continuousOn (hconnection.add hdrift).norm).bddAbove
  obtain ⟨zerothBound, hzerothBound⟩ := (hcompact.image_of_continuousOn hzeroth).bddAbove
  exact ⟨ellipticity, hellipticity, traceBound, driftBound, zerothBound, helliptic,
    fun point hpoint => htraceBound ⟨point, hpoint, rfl⟩,
    fun point hpoint => hdriftBound ⟨point, hpoint, rfl⟩,
    fun point hpoint => hzerothBound ⟨point, hpoint, rfl⟩⟩

end

end JSPPenrose.SurfaceCalculus

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology Matrix.Norms.Elementwise

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def surfaceDriftInCoordinates (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : SurfaceVectorField S) (coordinate : SurfacePoint) : SurfacePoint :=
  WithLp.toLp 2 (fun first => ∑ second, (surface.surfaceChartMetric data center coordinate)⁻¹ first second *
    surface.surfaceVectorCovector data center field coordinate second)

theorem surfaceDriftInCoordinates_contDiffAt (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (center : S) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    ContDiffAt ℝ ∞ (surface.surfaceDriftInCoordinates data center field) coordinate := by
  have hinverse := SurfaceCalculus.inverse_contDiffAt
    (surface.surfaceChartMetric_contDiffAt data center hcoordinate)
    (surface.surfaceChartMetric_posDef data center hcoordinate).det_pos.ne'
  have hcovector := surface.surfaceVectorCovector_contDiffAt data center field hfield hcoordinate
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp coordinate
  apply contDiffAt_pi.mpr
  intro first
  apply ContDiffAt.sum
  intro second _
  exact ((SurfaceCalculus.entryMap first second).contDiff.contDiffAt.comp coordinate hinverse).mul
    ((ContinuousLinearMap.proj second : SurfaceCalculus.CartesianSurfacePoint →L[ℝ] ℝ).contDiff.contDiffAt.comp coordinate hcovector)

theorem scalar_derivative_surfaceDriftInCoordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (function : S → ℝ) {coordinate : SurfacePoint}
    (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function ((chartAt SurfacePoint center).symm coordinate)) :
    fderiv ℝ (function ∘ (chartAt SurfacePoint center).symm) coordinate
        (surface.surfaceDriftInCoordinates data center field coordinate) =
      mvfderiv (I := 𝓡 2) function ((chartAt SurfacePoint center).symm coordinate)
        (field ((chartAt SurfacePoint center).symm coordinate)) := by
  rw [SurfaceCalculus.fderiv_eq_sum_partial,
    surface.surfaceVectorCovector_pairing data center field function hcoordinate hfunction]
  simp only [surfaceDriftInCoordinates, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  ring

theorem surface_classical_operator_in_coordinates (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (center : S) (field : SurfaceVectorField S)
    (zeroth function : S → ℝ) (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    {coordinate : SurfacePoint} (hcoordinate : coordinate ∈ (chartAt SurfacePoint center).target) :
    Elliptic.nondivOperator (SurfaceCalculus.coordinatePrincipal (surface.surfaceChartMetric data center))
        (fun other => SurfaceCalculus.coordinateLaplacianDrift (surface.surfaceChartMetric data center) other +
          (2 : ℝ) • surface.surfaceDriftInCoordinates data center field other)
        (zeroth ∘ (chartAt SurfacePoint center).symm) (function ∘ (chartAt SurfacePoint center).symm) coordinate =
      -surface.surfaceLaplacian data function ((chartAt SurfacePoint center).symm coordinate) +
        2 * mvfderiv (I := 𝓡 2) function ((chartAt SurfacePoint center).symm coordinate)
          (field ((chartAt SurfacePoint center).symm coordinate)) +
        zeroth ((chartAt SurfacePoint center).symm coordinate) *
          function ((chartAt SurfacePoint center).symm coordinate) := by
  have hinverse := (contMDiffOn_chart_symm (I := 𝓡 2) (x := center) (n := ∞)).contMDiffAt
    ((chartAt SurfacePoint center).open_target.mem_nhds hcoordinate)
  have hcoordinateFunction := (hfunction.contMDiffAt.comp coordinate hinverse).contDiffAt
  have hext : coordinate ∈ (extChartAt (𝓡 2) center).target := by
    rwa [surfaceChart_target_eq center]
  erw [SurfaceCalculus.coordinateLaplacian_nondivergence _ _ _ _ _
    (hcoordinateFunction.of_le (by simp)), map_smul, smul_eq_mul,
    surface.scalar_derivative_surfaceDriftInCoordinates data center field function hcoordinate
      (hfunction.mdifferentiableAt (by simp)),
    ← surface.surfaceLaplacian_eq_coordinates data center function hfunction hext]
  rfl

end

end JSPPenrose.EmbeddedSurface
