module

public import JSPPenrose.FrozenGradientResidual

/-!
An actual weak divergence solution has a constructed constant-matrix
harmonic comparison. Its H01 correction energy is controlled by the
coefficient oscillation and the original L2 divergence forcing.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

private theorem vectorOfClasses_sub
    {region : Set SpatialPoint} (first second : SpatialIndex → L2D region) :
    vectorOfClasses (fun index => first index - second index) =
      vectorOfClasses first - vectorOfClasses second := by
  unfold vectorOfClasses
  rw [← map_sub]
  congr 1

theorem exists_frozen_divergence_comparison
    (matrix : CovariantTensor) (ellipticity matrixBound : ℝ)
    (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound)
    (hbound : ∀ row column, |matrix row column| ≤ matrixBound)
    (hsymmetric : ∀ row column, matrix row column = matrix column row)
    (hcoercive : ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (Elliptic.matrixCLM matrix vector) vector)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (graph : H1amb (ball center radius)) (hgraph : graph ∈ W12 (ball center radius))
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict (ball center radius)))
    (hflux : flux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (hweak : ∀ test : H01 (ball center radius),
      inner ℝ flux (vectorOfClasses (fun index => (test : H1amb (ball center radius)) index.succ)) = 0)
    (oscillation : ℝ) (hoscillation : 0 ≤ oscillation)
    (hcoefficient : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖Elliptic.matrixCLM matrix - coefficient point‖ ≤ oscillation) :
    ∃ correction : H01 (ball center radius),
      let harmonic := graph - (correction : H1amb (ball center radius))
      harmonic ∈ W12 (ball center radius) ∧
      (∀ test : H01 (ball center radius),
        (∑ row, ∑ column, matrix row column * inner ℝ (harmonic row.succ)
          ((test : H1amb (ball center radius)) column.succ)) = 0) ∧
      (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        2 * ellipticity⁻¹ ^ 2 *
          (oscillation ^ 2 * ‖vectorOfClasses (fun index => graph index.succ)‖ ^ 2 + ‖forcing‖ ^ 2) := by
  let region := ball center radius
  let fluxComponents := EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region) flux
  have hcomponents : vectorOfClasses fluxComponents = flux :=
    (EllipticPdes.H1Graph.lpPiLpEquiv (volume.restrict region)).symm_apply_apply flux
  let residual (index : SpatialIndex) := constantGradientFlux matrix graph index - fluxComponents index
  have hresidualPairing (test : H01 region) :
      (∑ row, ∑ column, matrix row column * inner ℝ (graph row.succ)
        ((test : H1amb region) column.succ)) =
      ∑ index, inner ℝ (residual index) ((test : H1amb region) index.succ) := by
    have hzero : (∑ index, inner ℝ (fluxComponents index) ((test : H1amb region) index.succ)) = 0 := by
      rw [← vectorOfClasses_inner, hcomponents]
      exact hweak test
    simp only [residual, inner_sub_left, Finset.sum_sub_distrib, constantGradientFlux_pairing, hzero, sub_zero]
  obtain ⟨correction, hcomparison⟩ := exists_weak_harmonic_replacement matrix ellipticity matrixBound
    hellipticity hmatrixBound hbound hcoercive center hradius graph hgraph residual hresidualPairing
  dsimp only at hcomparison
  have hvector : vectorOfClasses residual = vectorOfClasses (constantGradientFlux matrix graph) - flux := by
    rw [show residual = fun index => constantGradientFlux matrix graph index - fluxComponents index from rfl,
      vectorOfClasses_sub, hcomponents]
  have hnorm : (∑ index : SpatialIndex, ‖residual index‖ ^ 2) = ‖vectorOfClasses residual‖ ^ 2 := by
    simp only [vectorOfClasses, LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
  have hresidualEnergy := frozen_gradient_residual_energy isOpen_ball.measurableSet matrix hsymmetric
    graph coefficient flux forcing hflux oscillation hoscillation hcoefficient
  dsimp only at hresidualEnergy
  have henergy := hcomparison.2.2
  rw [hnorm, hvector] at henergy
  refine ⟨correction, ?_⟩
  dsimp only
  refine ⟨hcomparison.1, hcomparison.2.1, ?_⟩
  exact henergy.trans ((mul_le_mul_of_nonneg_left hresidualEnergy (sq_nonneg _)).trans_eq (by ring))

end

end JSPPenrose.CompactFlatHessian
