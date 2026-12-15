module

public import JSPPenrose.NormalizedWeakGradientStep

/-! Frozen comparison permits an arbitrary divergence-free L2 forcing reference. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open NonlinearEvans Campanato

theorem exists_divergence_free_reference_excess_step
    (ellipticity matrixBound : ℝ) (hellipticity : 0 < ellipticity) (hmatrixBound : 0 ≤ matrixBound) :
    ∃ constant ≥ (0 : ℝ), ∀ (matrix : CovariantTensor),
      (∀ row column, |matrix row column| ≤ matrixBound) →
      (∀ row column, |matrix row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ vector : SpatialPoint, ellipticity * ‖vector‖ ^ 2 ≤
        inner ℝ (Elliptic.matrixCLM matrix vector) vector) →
      ‖Elliptic.matrixCLM matrix‖ ≤ matrixBound →
      (Elliptic.matrixCLM matrix : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric →
      ∀ (center : SpatialPoint) {radius : ℝ}, 0 < radius →
      ∀ (graph : H1amb (ball center radius)), graph ∈ W12 (ball center radius) →
      ∀ (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
      (flux forcing reference : Lp SpatialPoint 2 (volume.restrict (ball center radius))),
      (flux =ᵐ[volume.restrict (ball center radius)] fun point =>
        coefficient point (vectorOfClasses (fun index => graph index.succ) point) - forcing point) →
      (∀ test : H01 (ball center radius),
        inner ℝ flux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) →
      (∀ test : H01 (ball center radius),
        inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) →
      ∀ coefficientHolder forcingHolder exponent : ℝ,
      0 ≤ coefficientHolder → 0 ≤ forcingHolder →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        ‖Elliptic.matrixCLM matrix - coefficient point‖ ≤ coefficientHolder * radius ^ exponent) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        ‖forcing point - reference point‖ ≤ forcingHolder * radius ^ exponent) →
      ∀ {ratio : ℝ}, 0 < ratio → ratio < 1 / 2 →
      let gradient := vectorOfClasses (fun index => graph index.succ)
      let outer := volume.restrict (ball center radius)
      let innerMeasure := volume.restrict (ball center (radius * (ratio / 2048)))
      let factor := constant * ratio * volume.real (closedBall (0 : SpatialPoint) ratio)
      rmsDeviation innerMeasure gradient ^ 2 ≤
        (4 * factor / (ratio / 2048) ^ 3) * rmsDeviation outer gradient ^ 2 +
        (2 * ellipticity⁻¹ ^ 2 * (4 * factor + 2) / (ratio / 2048) ^ 3) *
          radius ^ (2 * exponent) *
            (coefficientHolder ^ 2 *
              (rmsDeviation outer gradient ^ 2 + ‖average outer gradient‖ ^ 2) + forcingHolder ^ 2) := by
  obtain ⟨constant, hconstant, hstep⟩ := exists_normalized_weak_gradient_excess_step
    ellipticity matrixBound hellipticity hmatrixBound
  refine ⟨constant, hconstant, ?_⟩
  intro matrix hentries hclose hcoercive hoperator hsymmetric center radius hradius graph hgraph
    coefficient flux forcing reference hflux hweak hreference coefficientHolder forcingHolder exponent
    hcoefficientHolder hforcingHolder hcoefficient hforcing ratio hratio hratioSmall
  let shiftedFlux := flux + reference
  let shiftedForcing := forcing - reference
  have hshiftedFlux : shiftedFlux =ᵐ[volume.restrict (ball center radius)] fun point =>
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - shiftedForcing point := by
    filter_upwards [Lp.coeFn_add flux reference, Lp.coeFn_sub forcing reference, hflux]
      with point hadd hsub hpoint
    change (flux + reference) point =
      coefficient point (vectorOfClasses (fun index => graph index.succ) point) - (forcing - reference) point
    rw [hadd, hsub, Pi.add_apply, Pi.sub_apply, hpoint]
    abel
  have hshiftedWeak (test : H01 (ball center radius)) :
      inner ℝ shiftedFlux (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
    change inner ℝ (flux + reference) _ = 0
    rw [inner_add_left, hweak test, hreference test, add_zero]
  have hshiftedForcing : ∀ᵐ point ∂volume.restrict (ball center radius),
      ‖shiftedForcing point - (0 : SpatialPoint)‖ ≤ forcingHolder * radius ^ exponent := by
    filter_upwards [Lp.coeFn_sub forcing reference, hforcing] with point hsub hpoint
    simpa only [shiftedForcing, hsub, sub_zero, Pi.sub_apply] using hpoint
  exact hstep matrix hentries hclose hcoercive hoperator hsymmetric center hradius graph hgraph
    coefficient shiftedFlux shiftedForcing hshiftedFlux hshiftedWeak coefficientHolder forcingHolder exponent
    hcoefficientHolder hforcingHolder hcoefficient 0 hshiftedForcing hratio hratioSmall

end

end JSPPenrose.CompactFlatHessian
