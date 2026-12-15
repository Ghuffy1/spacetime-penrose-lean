module

public import JSPPenrose.FrozenDivergenceComparison
public import JSPPenrose.ConstantFluxCancellation

/-!
The forcing in a weak frozen-coefficient comparison may be centered
by any constant vector. A Holder modulus then gives the expected
small-radius correction bound, with the original gradient energy.
-/

@[expose] public section

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology RealInnerProductSpace ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans

theorem exists_centered_frozen_comparison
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
    (coefficientOscillation forcingOscillation : ℝ)
    (hcoefficientOscillation : 0 ≤ coefficientOscillation) (hforcingOscillation : 0 ≤ forcingOscillation)
    (hcoefficient : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖Elliptic.matrixCLM matrix - coefficient point‖ ≤ coefficientOscillation)
    (forcingCenter : SpatialPoint)
    (hforcing : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖forcing point - forcingCenter‖ ≤ forcingOscillation) :
    ∃ correction : H01 (ball center radius),
      let harmonic := graph - (correction : H1amb (ball center radius))
      harmonic ∈ W12 (ball center radius) ∧
      (∀ test : H01 (ball center radius),
        (∑ row, ∑ column, matrix row column * inner ℝ (harmonic row.succ)
          ((test : H1amb (ball center radius)) column.succ)) = 0) ∧
      (∑ index : SpatialIndex, ‖(correction : H1amb (ball center radius)) index.succ‖ ^ 2) ≤
        2 * ellipticity⁻¹ ^ 2 *
          (coefficientOscillation ^ 2 * ‖vectorOfClasses (fun index => graph index.succ)‖ ^ 2 +
            forcingOscillation ^ 2 * volume.real (ball center radius)) := by
  let region : Opens SpatialPoint := ⟨ball center radius, isOpen_ball⟩
  letI : IsFiniteMeasure (volume.restrict (region : Set SpatialPoint)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (μ := (volume : Measure SpatialPoint))
      (ball_subset_closedBall (x := center) (ε := radius))).trans_lt
      (isCompact_closedBall center radius).measure_lt_top⟩
  let constantComponents := constantFluxClasses region forcingCenter
  let constant := vectorOfClasses constantComponents
  let shiftedFlux := flux + constant
  let shiftedForcing := forcing - constant
  have hconstant : constant =ᵐ[volume.restrict region] fun _ => forcingCenter := by
    filter_upwards [vectorOfClasses_ae constantComponents,
      ae_all_iff.mpr (fun index => (memLp_const (p := (2 : ℝ≥0∞)) (forcingCenter index)).coeFn_toLp)]
      with point hvector hentries
    rw [hvector]
    ext index
    exact hentries index
  have hshiftedForcing : shiftedForcing =ᵐ[volume.restrict region] fun point => forcing point - forcingCenter := by
    filter_upwards [Lp.coeFn_sub forcing constant, hconstant] with point hsub hconst
    rw [hsub, Pi.sub_apply, hconst]
  have hshiftedFlux : shiftedFlux =ᵐ[volume.restrict region] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - shiftedForcing point := by
    filter_upwards [Lp.coeFn_add flux constant, hconstant, hflux, hshiftedForcing]
      with point hadd hconst hfluxPoint hforcingPoint
    rw [hadd, Pi.add_apply, hconst, hfluxPoint, hforcingPoint]
    abel
  have hshiftedWeak (test : H01 (region : Set SpatialPoint)) :
      inner ℝ shiftedFlux (vectorOfClasses (fun index => (test : H1amb region) index.succ)) = 0 := by
    rw [show shiftedFlux = flux + constant from rfl, inner_add_left, hweak test]
    rw [show constant = vectorOfClasses constantComponents from rfl, vectorOfClasses_inner]
    simpa only [zero_add, constantComponents] using constant_flux_pairing_eq_zero region forcingCenter test
  have hforcingEnergy : ‖shiftedForcing‖ ^ 2 ≤ forcingOscillation ^ 2 * volume.real (ball center radius) := by
    have hpoint : ∀ᵐ point ∂volume.restrict region, ‖shiftedForcing point‖ ^ 2 ≤ forcingOscillation ^ 2 := by
      filter_upwards [hshiftedForcing, hforcing] with point hequal hboundPoint
      rw [hequal]
      exact (sq_le_sq₀ (norm_nonneg _) hforcingOscillation).mpr hboundPoint
    have hintegrable : Integrable (fun point => ‖shiftedForcing point‖ ^ 2) (volume.restrict region) :=
      (memLp_two_iff_integrable_sq_norm (Lp.memLp shiftedForcing).aestronglyMeasurable).mp
        (Lp.memLp shiftedForcing)
    have hboundIntegral := integral_mono_ae hintegrable (integrable_const (forcingOscillation ^ 2)) hpoint
    have hnormIdentity : ‖shiftedForcing‖ ^ 2 =
        ∫ point in region, ‖shiftedForcing point‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq shiftedForcing, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun point => real_inner_self_eq_norm_sq _)
    rw [← hnormIdentity, integral_const, smul_eq_mul] at hboundIntegral
    rw [MeasureTheory.measureReal_restrict_apply_univ, mul_comm] at hboundIntegral
    have hregion : (region : Set SpatialPoint) = ball center radius := rfl
    simpa only [hregion] using hboundIntegral
  obtain ⟨correction, hcomparison⟩ := exists_frozen_divergence_comparison matrix ellipticity matrixBound
    hellipticity hmatrixBound hbound hsymmetric hcoercive center hradius graph hgraph coefficient
    shiftedFlux shiftedForcing hshiftedFlux hshiftedWeak coefficientOscillation hcoefficientOscillation hcoefficient
  dsimp only at hcomparison
  refine ⟨correction, ?_⟩
  dsimp only
  refine ⟨hcomparison.1, hcomparison.2.1, hcomparison.2.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hforcingEnergy) (by positivity)

end

end JSPPenrose.CompactFlatHessian
