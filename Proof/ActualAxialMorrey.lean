module

public import ActualAxialHolder
public import ActualHolderMorrey

/-! Bounded scalar forcing preserves a common Morrey bound for the actual axial Hessian row. -/

@[expose] public section

namespace JSPPenrose.FixedAxis

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NonlinearEvans

theorem exists_uniform_inhomogeneous_hessian_row_morrey
    (center : EuclideanSpace ℝ (Fin 3)) (radius lower size sourceBound : ℝ)
    (hradius : 0 < radius) (hlower : 0 < lower) (hsize : 0 ≤ size) (hsourceBound : 0 ≤ sourceBound) :
    ∃ exponent : ℝ, 0 < exponent ∧ exponent ≤ 1 ∧ ∃ constant ≥ (0 : ℝ),
      ∀ (function : EuclideanSpace ℝ (Fin 3) → ℝ)
      (first : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (second : Fin 3 → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        function (EllipticPdes.Embedding.gradCLM first) volume →
      (∀ row, EllipticPdes.HasWeakFDerivOn ⟨ball center radius, isOpen_ball⟩
        (first row) (second row) volume) →
      ∀ (hfirstLp : ∀ row, MemLp (first row) 2 (volume.restrict (ball center radius))),
      (∀ row column, MemLp (fun point => second row point (EuclideanSpace.single column 1))
        2 (volume.restrict (ball center radius))) →
      ∀ (axis : Fin 3) (coefficient scalarSource : SpatialPoint → ℝ),
      AEStronglyMeasurable coefficient (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        lower ≤ coefficient point ∧ coefficient point ≤ 1) →
      AEStronglyMeasurable scalarSource (volume.restrict (ball center radius)) →
      (∀ᵐ point ∂volume.restrict (ball center radius), |scalarSource point| ≤ sourceBound) →
      (∀ᵐ point ∂volume.restrict (ball center radius),
        (∑ row, second row point (EuclideanSpace.single row 1)) +
          (coefficient point - 1) * second axis point (EuclideanSpace.single axis 1) = scalarSource point) →
      ‖(hfirstLp axis).toLp (first axis)‖ ≤ size →
      ∀ point ∈ ball center (radius / 8), ∀ scale : ℝ, 0 < scale → scale ≤ min (radius / 16) 1 →
        (∫ other in ball point scale,
          ∑ column : Fin 3, (second axis other (EuclideanSpace.single column 1)) ^ 2) ≤
            constant * scale ^ (1 + 2 * exponent) := by
  obtain ⟨holderExponent, hholderExponent, holderConstant, hholderConstant, hholder⟩ :=
    exists_uniform_bounded_source_axial_holder center radius lower size sourceBound
      hradius hlower hsize hsourceBound
  obtain ⟨rowConstant, hrowConstant, hmorrey⟩ :=
    exists_holder_gradient_morrey_bound_with_forcing lower holderExponent holderConstant
      hlower hholderExponent hholderConstant
  let exponent := min holderExponent 1
  let forcingFactor := (2 / lower) * (1 / lower + 1)
  let forcingConstant := 8 * (Real.pi * 4 / 3) * sourceBound ^ 2
  let constant := rowConstant + forcingFactor * forcingConstant
  have hexponent : 0 < exponent := lt_min hholderExponent zero_lt_one
  have hforcingFactor : 0 ≤ forcingFactor := by dsimp only [forcingFactor]; positivity
  have hforcingConstant : 0 ≤ forcingConstant := by dsimp only [forcingConstant]; positivity
  have hconstant : 0 ≤ constant := add_nonneg hrowConstant (mul_nonneg hforcingFactor hforcingConstant)
  refine ⟨exponent, hexponent, min_le_right _ _, constant, hconstant, ?_⟩
  intro function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
    hcoefficient hcoefficientRange hsource hsourceSize hequation hsizeBound
  letI : IsFiniteMeasure (volume.restrict (ball center radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hsourceSix : MemLp scalarSource 6 (volume.restrict (ball center radius)) :=
    (memLp_top_of_bound hsource sourceBound
      (by simpa only [Real.norm_eq_abs] using hsourceSize)).mono_exponent le_top
  obtain ⟨representative, hcontinuous, hrepresentative, hmodulus, _⟩ :=
    hholder function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
      hcoefficient hcoefficientRange hsource hsourceSize hequation hsizeBound
  obtain ⟨graph, hgraph, hvalue, hpartials, flux, forcing, hforcing,
    hforcingSix, hforcingNorm, hfluxModel, hweak⟩ :=
    exists_inhomogeneous_derivative_graph_and_flux ⟨ball center radius, isOpen_ball⟩
      function first second hfirst hsecond hfirstLp hsecondLp axis coefficient scalarSource
      hsourceSix hequation
  let operator := fun point => diagonalOperator axis (coefficient point)
  have hcoercive : ∀ᵐ point ∂volume.restrict (ball center radius), ∀ vector,
      lower * ‖vector‖ ^ 2 ≤ inner ℝ (operator point vector) vector := by
    filter_upwards [hcoefficientRange] with point hpoint
    exact (diagonalOperator_bounds axis lower (coefficient point) hlower hpoint.1 hpoint.2).1
  have hbound : ∀ᵐ point ∂volume.restrict (ball center radius), ‖operator point‖ ≤ 1 := by
    filter_upwards [hcoefficientRange] with point hpoint
    exact (diagonalOperator_bounds axis lower (coefficient point) hlower hpoint.1 hpoint.2).2
  have hquarterSubset : ball center (radius / 4) ⊆ ball center radius :=
    ball_subset_ball (by linarith)
  obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph, hcomponents,
    hrestrictedForcing, hrestrictedCoercive, hrestrictedBound, hrestrictedFlux, hrestrictedWeak⟩ :=
    exists_restricted_elliptic_equation isOpen_ball.measurableSet isOpen_ball.measurableSet
      hquarterSubset graph hgraph operator flux forcing lower 1 hcoercive hbound hfluxModel hweak
  have hrestrictedRepresentative : representative =ᵐ[volume.restrict (ball center (radius / 4))]
      restrictedGraph 0 := by
    filter_upwards [hrepresentative, ae_restrict_of_ae_restrict_of_subset hquarterSubset hvalue, hcomponents 0]
      with x hrep hval hres
    exact hrep.trans (hval.symm.trans hres.symm)
  have hrows (i : Fin 3) : (restrictedGraph i.succ : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball center (radius / 4))] fun x => second axis x (EuclideanSpace.single i 1) := by
    filter_upwards [hcomponents i.succ, ae_restrict_of_ae_restrict_of_subset hquarterSubset (hpartials i)]
      with x hc hp
    exact hc.trans hp
  have hrow : (fun other =>
      ‖vectorOfClasses (fun column => restrictedGraph column.succ) other‖ ^ 2)
      =ᵐ[volume.restrict (ball center (radius / 4))]
      fun other => ∑ column : Fin 3, (second axis other (EuclideanSpace.single column 1)) ^ 2 := by
    filter_upwards [vectorOfClasses_ae (fun column => restrictedGraph column.succ),
      ae_all_iff.mpr hrows]
      with other hvector hentries
    rw [hvector, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro column _
    change (restrictedGraph column.succ other) ^ 2 = _
    rw [hentries column]
  intro point hpoint scale hscale hscaleSmall
  have hpointQuarter : point ∈ ball center (radius / 4) :=
    ball_subset_ball (by linarith) hpoint
  have hscaleSubset : ball point (2 * scale) ⊆ ball center (radius / 4) := by
    apply ball_subset_ball'
    have hdistance : dist point center < radius / 8 := hpoint
    have hsmall := hscaleSmall.trans (min_le_left _ _)
    linarith
  have hestimate := hmorrey ⟨ball center (radius / 4), isOpen_ball⟩ restrictedGraph
    hrestrictedGraph operator restrictedFlux restrictedForcing hrestrictedCoercive hrestrictedBound
    hrestrictedFlux hrestrictedWeak representative hrestrictedRepresentative hmodulus
    point hpointQuarter scale hscale hscaleSubset
  have hinnerSubset : ball point scale ⊆ ball center (radius / 4) :=
    (ball_subset_ball (by linarith : scale ≤ 2 * scale)).trans hscaleSubset
  have henergyIdentity := integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset hinnerSubset hrow)
  rw [henergyIdentity] at hestimate
  have hforcingEnergy : (∫ other in ball point (2 * scale), ‖restrictedForcing other‖ ^ 2) ≤
      forcingConstant * scale ^ 3 := by
    letI : IsFiniteMeasure (volume.restrict (ball point (2 * scale))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hforcingSize : ∀ᵐ other ∂volume.restrict (ball point (2 * scale)),
        ‖restrictedForcing other‖ ≤ sourceBound := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hscaleSubset hrestrictedForcing,
        ae_restrict_of_ae_restrict_of_subset (hscaleSubset.trans hquarterSubset) hforcing,
        ae_restrict_of_ae_restrict_of_subset (hscaleSubset.trans hquarterSubset) hsourceSize]
        with other hrestricted hactual hsize
      rw [hrestricted, hactual, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs]
      exact hsize
    have henergy := integral_mono_ae
      ((memLp_two_iff_integrable_sq_norm
        ((Lp.memLp restrictedForcing).mono_measure (Measure.restrict_mono hscaleSubset le_rfl)).aestronglyMeasurable).mp
          ((Lp.memLp restrictedForcing).mono_measure (Measure.restrict_mono hscaleSubset le_rfl)))
      (integrable_const (sourceBound ^ 2))
      (hforcingSize.mono fun other hother => (sq_le_sq₀ (norm_nonneg _) hsourceBound).mpr hother)
    calc
      _ ≤ ∫ _other in ball point (2 * scale), sourceBound ^ 2 := henergy
      _ = forcingConstant * scale ^ 3 := by
        rw [setIntegral_const, smul_eq_mul]
        simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
          ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * scale),
          ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]
        dsimp only [forcingConstant]
        ring
  have hscaleOne : scale ≤ 1 := hscaleSmall.trans (min_le_right _ _)
  have hholderPower : scale ^ (1 + 2 * holderExponent) ≤ scale ^ (1 + 2 * exponent) :=
    Real.rpow_le_rpow_of_exponent_ge hscale hscaleOne
      (by dsimp only [exponent]; linarith [min_le_left holderExponent (1 : ℝ)])
  have hcubicPower : scale ^ 3 ≤ scale ^ (1 + 2 * exponent) := by
    rw [← Real.rpow_natCast scale (3 : ℕ)]
    apply Real.rpow_le_rpow_of_exponent_ge hscale hscaleOne
    have hexponentOne : exponent ≤ 1 := min_le_right _ _
    norm_num
    linarith
  calc
    _ ≤ rowConstant * scale ^ (1 + 2 * holderExponent) +
        forcingFactor * (∫ other in ball point (2 * scale), ‖restrictedForcing other‖ ^ 2) := hestimate
    _ ≤ rowConstant * scale ^ (1 + 2 * exponent) +
        forcingFactor * (forcingConstant * scale ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hholderPower hrowConstant)
        (mul_le_mul_of_nonneg_left hforcingEnergy hforcingFactor)
    _ ≤ rowConstant * scale ^ (1 + 2 * exponent) +
        forcingFactor * (forcingConstant * scale ^ (1 + 2 * exponent)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcubicPower hforcingConstant) hforcingFactor)
    _ = constant * scale ^ (1 + 2 * exponent) := by dsimp only [constant]; ring

end

end JSPPenrose.FixedAxis

#print axioms JSPPenrose.FixedAxis.exists_uniform_inhomogeneous_hessian_row_morrey
