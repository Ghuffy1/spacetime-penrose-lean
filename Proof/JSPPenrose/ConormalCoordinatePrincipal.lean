module

public import JSPPenrose.ConormalBoundaryGeometry
public import JSPPenrose.FiniteGradientRepresentation

/-!
The weighted principal in the supplied boundary coordinates is evaluated
on the metric gradients of the actual coordinate functions. Its quadratic
form agrees with the intrinsic weighted energy on the strict upper side.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose

open Bundle FiberBundle Filter Manifold Matrix Metric Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace
open EllipticPdes.Sobolev

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothCoordinateChart

def coordinateCovectorGradient (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (index : SpatialIndex) : SpatialVectorField M :=
  data.gradient (fun point => chart.chart point index)

-- Preserve the original ambient Hausdorff instance in this public statement.
set_option linter.unusedSectionVars false in
theorem gradient_eq_coordinateCovector_sum (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (scalar : M → ℝ)
    (hscalar : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ scalar)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    data.gradient scalar (chart.chart.symm point) =
      ∑ index, partialD index (scalar ∘ chart.chart.symm) point •
        chart.coordinateCovectorGradient data index (chart.chart.symm point) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let basis := chart.coordinateBasis hpoint
  have hcoordinate (index : SpatialIndex) : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ)
      (fun other => chart.chart other index) (chart.chart.symm point) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp_contMDiffAt
      (chart.chart_smooth.contMDiffAt
        (chart.chart.open_source.mem_nhds (chart.chart.map_target hpoint)))).mdifferentiableAt (by simp)
  have hpairing (index direction : SpatialIndex) :
      data.metric.inner (chart.chart.symm point)
        (chart.coordinateCovectorGradient data index (chart.chart.symm point)) (basis direction) =
          if index = direction then 1 else 0 := by
    rw [coordinateCovectorGradient, data.gradient_pairing]
    change mvfderiv (I := 𝓡∂ 3) (fun other => chart.chart other index) (chart.chart.symm point)
      (chart.coordinateBasis hpoint direction) = _
    rw [← chart.coordinateVector_eq_basis direction hpoint,
      chart.coordinateVector_derivative direction hpoint (hcoordinate index)]
    have hlocal : (fun other => chart.chart other index) ∘ chart.chart.symm =ᶠ[𝓝 point]
        (fun other : SpatialPoint => other index) := by
      filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
      change chart.chart (chart.chart.symm other) index = other index
      rw [chart.chart.right_inv hother]
    change fderiv ℝ ((fun other => chart.chart other index) ∘ chart.chart.symm) point
      (spatialDirection direction) = _
    rw [hlocal.fderiv_eq]
    change (fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) index) point) (spatialDirection direction) = _
    rw [(EuclideanSpace.proj (𝕜 := ℝ) index).fderiv]
    change (Pi.single direction 1 : SpatialIndex → ℝ) index = _
    simp [Pi.single_apply]
  have htest (direction : SpatialIndex) :
      data.metric.inner (chart.chart.symm point) (data.gradient scalar (chart.chart.symm point))
          (basis direction) =
        data.metric.inner (chart.chart.symm point)
          (∑ index, partialD index (scalar ∘ chart.chart.symm) point •
            chart.coordinateCovectorGradient data index (chart.chart.symm point)) (basis direction) := by
    rw [data.gradient_pairing]
    change mvfderiv (I := 𝓡∂ 3) scalar (chart.chart.symm point)
      (chart.coordinateBasis hpoint direction) = _
    rw [← chart.coordinateVector_eq_basis direction hpoint,
      chart.coordinateVector_derivative direction hpoint (hscalar.mdifferentiableAt (by simp))]
    rw [chart.coordinateVector_eq_basis direction hpoint]
    dsimp only [basis] at hpairing
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, hpairing,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  apply ext_inner_right ℝ
  intro vector
  change data.metric.inner (chart.chart.symm point) _ vector = data.metric.inner (chart.chart.symm point) _ vector
  rw [← basis.sum_repr vector]
  simp only [map_sum, map_smul, smul_eq_mul, htest]

end SmoothCoordinateChart

namespace ConormalBoundaryPatch

def coordinateCovectorGradient (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (index : SpatialIndex) : SpatialVectorField M :=
  data.gradient (fun point => patch.coordinates.coordinate point index)

theorem coordinateCovectorGradient_smoothAt (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (index : SpatialIndex) {point : M} (hpoint : point ∈ patch.coordinates.domain) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other => TotalSpace.mk' SpatialPoint other (patch.coordinateCovectorGradient data index other)) point := by
  apply data.gradient_smooth
  exact (EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.comp_contMDiffAt
    (patch.coordinates.coordinate_smooth.contMDiffAt (patch.coordinates.domain_open.mem_nhds hpoint))

def principalMatrix (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ) : TensorField :=
  fun point row column =>
    4 * weight (patch.coordinates.parametrization point) *
      tensor (patch.coordinates.parametrization point)
        (patch.coordinateCovectorGradient data row (patch.coordinates.parametrization point))
        (patch.coordinateCovectorGradient data column (patch.coordinates.parametrization point))

theorem principalMatrix_pairing (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight first second : M → ℝ)
    (hfirst : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second)
    {point : SpatialPoint} (hpoint : point ∈ patch.openCoordinateRegion)
    (hpositive : 0 < point 0) :
    4 * weight (patch.coordinates.parametrization point) *
      tensor (patch.coordinates.parametrization point)
        (data.gradient first (patch.coordinates.parametrization point))
        (data.gradient second (patch.coordinates.parametrization point)) =
      ∑ row, ∑ column, patch.principalMatrix data tensor weight point row column *
        partialD row (first ∘ patch.coordinates.parametrization) point *
        partialD column (second ∘ patch.coordinates.parametrization) point := by
  have htarget := patch.mem_interiorCoordinateChart_target le_rfl
    (show point ∈ closedBall patch.base patch.radius ∩ NeumannReflection.upperHalfSpace (0 : SpatialIndex) from
      ⟨ball_subset_closedBall hpoint.1, hpositive⟩)
  have hfirstGradient := patch.interiorCoordinateChart.gradient_eq_coordinateCovector_sum data first hfirst htarget
  have hsecondGradient := patch.interiorCoordinateChart.gradient_eq_coordinateCovector_sum data second hsecond htarget
  change data.gradient first (patch.coordinates.parametrization point) =
    ∑ index, partialD index (first ∘ patch.coordinates.parametrization) point •
      patch.coordinateCovectorGradient data index (patch.coordinates.parametrization point) at hfirstGradient
  change data.gradient second (patch.coordinates.parametrization point) =
    ∑ index, partialD index (second ∘ patch.coordinates.parametrization) point •
      patch.coordinateCovectorGradient data index (patch.coordinates.parametrization point) at hsecondGradient
  rw [hfirstGradient, hsecondGradient]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro row _
  apply Finset.sum_congr rfl
  intro column _
  dsimp only [principalMatrix]
  ring

theorem principalMatrix_smooth (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (htensor : ContMDiff (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point (tensor point)))
    (hweight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight) (row column : SpatialIndex) :
    ContDiffOn ℝ ∞ (fun point => patch.principalMatrix data tensor weight point row column)
      patch.openCoordinateRegion := by
  have hentry : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point =>
      4 * weight point * tensor point (patch.coordinateCovectorGradient data row point)
        (patch.coordinateCovectorGradient data column point)) patch.coordinates.domain := by
    intro point hpoint
    exact ((contMDiffAt_const.mul (hweight point)).mul
      (SmoothInitialData.tensorEvaluation_smoothAt (htensor point)
        (patch.coordinateCovectorGradient_smoothAt data row hpoint)
        (patch.coordinateCovectorGradient_smoothAt data column hpoint))).contMDiffWithinAt
  have hparam := patch.coordinates.parametrization_smooth.mono
    (show patch.openCoordinateRegion ⊆ patch.coordinates.target from fun point hpoint =>
      ⟨ball_subset_closedBall hpoint.1, hpoint.2⟩)
  have hcomposed := hentry.comp hparam
    (fun point hpoint => patch.parametrization_mem_domain_of_mem_open_ball hpoint.1 hpoint.2)
  exact hcomposed.contDiffOn

theorem principalMatrix_symmetric (patch : ConormalBoundaryPatch M) (data : SmoothInitialData M)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (hsymmetric : ∀ point first second, tensor point first second = tensor point second first)
    (point : SpatialPoint) (row column : SpatialIndex) :
    patch.principalMatrix data tensor weight point row column =
      patch.principalMatrix data tensor weight point column row := by
  unfold principalMatrix
  rw [hsymmetric]

theorem principalMatrix_continuousOn_closedHalfBall (patch : ConormalBoundaryPatch M)
    (data : SmoothInitialData M) (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (htensor : ContMDiff (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) ∞
      (fun point => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ) point (tensor point)))
    (hweight : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ weight)
    {radius : ℝ} (hradius : radius < patch.radius) (row column : SpatialIndex) :
    ContinuousOn (fun point => patch.principalMatrix data tensor weight point row column)
      (closedBall patch.base radius ∩ NeumannReflection.closedUpperHalfSpace (0 : SpatialIndex)) := by
  apply ((patch.principalMatrix_smooth data tensor weight htensor hweight row column).continuousOn).mono
  intro point hpoint
  refine ⟨closedBall_subset_ball hradius hpoint.1, ?_⟩
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact hpoint.2

end ConormalBoundaryPatch

end JSPPenrose
