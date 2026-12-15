module

public import CoordinateHessianNormBound
public import JSPPenrose.LocalHessianDerivativeLimit

/-! The actual intrinsic Hessian density is controlled by original coordinate derivatives. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Matrix Metric Set
open CompactFlatHessian
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] in
theorem intrinsicHessianNormSq_eq_coordinateHessian (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (function : M → ℝ) {point : SpatialPoint}
    (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    data.intrinsicTensorNormSq (data.hessianTensor function) (chart.chart.symm point) =
      tensorNormSq (chart.metricInCoordinates data)
        (coordinateHessian (chart.metricInCoordinates data) (function ∘ chart.chart.symm)) point := by
  rw [chart.intrinsicTensorNormSq_eq_coordinates data (data.hessianTensor function) hpoint]
  have hentry (first second : SpatialIndex) :
      chart.tensorComponents (data.hessianTensor function) point first second =
        coordinateHessian (chart.metricInCoordinates data) (function ∘ chart.chart.symm) point first second := by
    simp only [tensorComponents, ← chart.coordinateVector_in_chart first hpoint,
      ← chart.coordinateVector_in_chart second hpoint]
    exact chart.hessianTensor_eq_coordinates_of_contMDiffAt_two data function first second hpoint hfunction
  simp only [tensorNormSq, hentry]

omit [T2Space M] in
theorem exists_compact_intrinsicHessianNormSq_bound (chart : SmoothCoordinateChart M)
    (data : SmoothInitialData M) (compact : Set SpatialPoint)
    (hcompact : IsCompact compact) (htarget : compact ⊆ chart.chart.target) :
    ∃ bound > (0 : ℝ), ∀ function : M → ℝ, ∀ point ∈ compact,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point) →
      data.intrinsicTensorNormSq (data.hessianTensor function) (chart.chart.symm point) ≤
        bound * (hessianSquare (function ∘ chart.chart.symm) point +
          ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2) := by
  let metric := chart.metricInCoordinates data
  have hinverse : ContinuousOn (fun point => (metric point)⁻¹) compact := by
    intro point hp
    exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hp))
      (chart.metricInCoordinates_posDef data (htarget hp)).det_pos.ne').continuousAt.continuousWithinAt
  obtain ⟨inverseBound, hinverseBound⟩ := hcompact.exists_bound_of_continuousOn hinverse
  have hconnection (upper first second : SpatialIndex) :
      ContinuousOn (fun point => coordinateChristoffel metric point upper first second) compact := by
    intro point hp
    exact (contDiffAt_coordinateChristoffel (chart.metricInCoordinates_contDiffAt data (htarget hp))
      (chart.metricInCoordinates_posDef data (htarget hp)).det_pos.ne' upper first second).continuousAt.continuousWithinAt
  choose connectionBounds hconnectionBounds using fun upper first second =>
    hcompact.exists_bound_of_continuousOn (hconnection upper first second)
  let connectionBound := 1 + ∑ upper, ∑ first, ∑ second,
    max 0 (connectionBounds upper first second)
  have hconnectionPositive : 0 < connectionBound := by
    have hnonnegative : 0 ≤ ∑ upper, ∑ first, ∑ second,
        max 0 (connectionBounds upper first second) :=
      Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
        Finset.sum_nonneg (fun _ _ => le_max_left _ _)))
    dsimp only [connectionBound]
    linarith only [hnonnegative]
  have hconnectionBound (upper first second : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      |coordinateChristoffel metric point upper first second| ≤ connectionBound := by
    have hsum : max 0 (connectionBounds upper first second) ≤
        ∑ a, ∑ b, ∑ c, max 0 (connectionBounds a b c) :=
      (Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ second)).trans
        ((Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => le_max_left _ _))
          (Finset.mem_univ first)).trans
          (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ =>
            Finset.sum_nonneg (fun _ _ => le_max_left _ _))) (Finset.mem_univ upper)))
    exact (hconnectionBounds upper first second point hp).trans
      ((le_max_right _ _).trans (hsum.trans (by dsimp only [connectionBound]; linarith)))
  let coefficient := 162 * (max 0 inverseBound) ^ 2 * (1 + 9 * connectionBound ^ 2)
  have hcoefficient : 0 ≤ coefficient := by dsimp only [coefficient]; positivity
  refine ⟨1 + coefficient, by linarith only [hcoefficient], ?_⟩
  intro function point hp hfunction
  have hraw := tensorNormSq_coordinateHessian_le metric (function ∘ chart.chart.symm) point
    (max 0 inverseBound) connectionBound (le_max_left _ _) hconnectionPositive.le
    ((hinverseBound point hp).trans (le_max_right _ _)) (fun upper first second =>
      hconnectionBound upper first second point hp)
  rw [chart.intrinsicHessianNormSq_eq_coordinateHessian data function (htarget hp) hfunction]
  have hnonnegative : 0 ≤ hessianSquare (function ∘ chart.chart.symm) point +
      ‖gradient (function ∘ chart.chart.symm) point‖ ^ 2 :=
    add_nonneg (hessianSquare_nonnegative _ _) (sq_nonneg _)
  exact (le_abs_self _).trans (hraw.trans (by
    change coefficient * _ ≤ (1 + coefficient) * _
    nlinarith only [hnonnegative]))

end

end JSPPenrose.SmoothCoordinateChart
