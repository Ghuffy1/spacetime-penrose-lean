module

public import JSPPenrose.WeakFrozenCoefficientComparison
public import JSPPenrose.LocalL2FluxEquation
public import JSPPenrose.WeakRegularizedSourceH1

/-!
The residual for freezing a divergence coefficient is constructed from
the actual gradient and forcing. Its L2 energy is bounded by the
coefficient oscillation times gradient energy and the forcing energy.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem constantGradientFlux_ae
    (matrix : CovariantTensor) (hsymmetric : ∀ row column, matrix row column = matrix column row)
    {region : Set SpatialPoint} (graph : H1amb region) :
    vectorOfClasses (constantGradientFlux matrix graph) =ᵐ[volume.restrict region]
      fun point => Elliptic.matrixCLM matrix
        (vectorOfClasses (fun index => graph index.succ) point) := by
  have hcomponent (column : SpatialIndex) : constantGradientFlux matrix graph column
      =ᵐ[volume.restrict region] fun point =>
        ∑ row, matrix row column * graph row.succ point := by
    have hsum := Lp.coeFn_fun_finsetSum (s := (Finset.univ : Finset SpatialIndex))
      (f := fun row => matrix row column • graph row.succ)
    filter_upwards [hsum, ae_all_iff.mpr (fun row => Lp.coeFn_smul (matrix row column) (graph row.succ))]
      with point hsumPoint hsmul
    change constantGradientFlux matrix graph column point = _
    rw [show constantGradientFlux matrix graph column =
      ∑ row : SpatialIndex, matrix row column • graph row.succ from rfl, hsumPoint]
    apply Finset.sum_congr rfl
    intro row _
    simpa only [Pi.smul_apply, smul_eq_mul] using hsmul row
  filter_upwards [vectorOfClasses_ae (constantGradientFlux matrix graph),
    vectorOfClasses_ae (fun index => graph index.succ), ae_all_iff.mpr hcomponent]
    with point hfrozen hgradient hcomponentPoint
  rw [hfrozen, hgradient]
  ext column
  change constantGradientFlux matrix graph column point = _
  rw [hcomponentPoint column]
  rw [Elliptic.matrixCLM_apply]
  apply Finset.sum_congr rfl
  intro row _
  rw [hsymmetric row column]

theorem frozen_gradient_residual_energy
    {region : Set SpatialPoint} (hregion : MeasurableSet region)
    (matrix : CovariantTensor) (hsymmetric : ∀ row column, matrix row column = matrix column row)
    (graph : H1amb region)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (flux forcing : Lp SpatialPoint 2 (volume.restrict region))
    (hflux : flux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point)
    (oscillation : ℝ) (hoscillation : 0 ≤ oscillation)
    (hcoefficient : ∀ᵐ point ∂volume.restrict region,
      ‖Elliptic.matrixCLM matrix - coefficient point‖ ≤ oscillation) :
    let residual := vectorOfClasses (constantGradientFlux matrix graph) - flux
    ‖residual‖ ^ 2 ≤
      2 * oscillation ^ 2 * ‖vectorOfClasses (fun index => graph index.succ)‖ ^ 2 +
        2 * ‖forcing‖ ^ 2 := by
  let frozen := vectorOfClasses (constantGradientFlux matrix graph)
  let gradient := vectorOfClasses (fun index => graph index.succ)
  let coefficientError := frozen - flux - forcing
  have herror : coefficientError =ᵐ[volume.restrict region] fun point =>
      (Elliptic.matrixCLM matrix - coefficient point) (gradient point) := by
    filter_upwards [Lp.coeFn_sub (frozen - flux) forcing, Lp.coeFn_sub frozen flux,
      constantGradientFlux_ae matrix hsymmetric graph, hflux] with point hsub hsubFlux hfrozen hfluxPoint
    change coefficientError point = _
    change frozen point = Elliptic.matrixCLM matrix (gradient point) at hfrozen
    rw [hsub, Pi.sub_apply, hsubFlux, Pi.sub_apply, hfrozen, hfluxPoint,
      ContinuousLinearMap.sub_apply]
    abel
  have hpoint : ∀ᵐ point ∂volume.restrict region,
      ‖coefficientError point‖ ≤ oscillation * ‖gradient point‖ := by
    filter_upwards [herror, hcoefficient] with point herrorPoint hbound
    rw [herrorPoint]
    exact ((Elliptic.matrixCLM matrix - coefficient point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))
  have herrorNorm : ‖coefficientError‖ ≤ oscillation * ‖gradient‖ := by
    have hdominated : ∀ᵐ point ∂volume.restrict region,
        ‖coefficientError point‖ ≤ ‖(oscillation • gradient) point‖ := by
      filter_upwards [hpoint, Lp.coeFn_smul oscillation gradient] with point hpointBound hsmul
      simpa only [hsmul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hoscillation] using hpointBound
    have hnorm := Lp.norm_le_norm_of_ae_le hdominated
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hoscillation] using hnorm
  have hdecomposition : frozen - flux = coefficientError + forcing := by
    dsimp only [coefficientError]
    abel
  have hnorm : ‖frozen - flux‖ ≤ oscillation * ‖gradient‖ + ‖forcing‖ := by
    rw [hdecomposition]
    exact (norm_add_le _ _).trans (add_le_add herrorNorm le_rfl)
  have hsquare := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm
  have hcross := two_mul_le_add_sq (oscillation * ‖gradient‖) ‖forcing‖
  dsimp only
  nlinarith [hsquare, hcross]

end

end JSPPenrose.CompactFlatHessian
