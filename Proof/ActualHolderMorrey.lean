module

public import ActualDivergenceCutoff
public import JSPPenrose.LocalAffineGraph
public import JSPPenrose.LocalEllipticRestriction
public import JSPPenrose.DeGiorgiBallCutoff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! A Holder representative and L2 divergence forcing give quantitative gradient Morrey energy. -/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set Metric TopologicalSpace
open scoped Topology ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity

private theorem volume_ball_three (center : EuclideanSpace ℝ (Fin 3))
    {radius : ℝ} (hradius : 0 < radius) :
    volume.real (ball center radius) = radius ^ 3 * (Real.pi * 4 / 3) := by
  simp only [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hradius.le,
    ENNReal.toReal_ofReal (show 0 ≤ Real.pi * 4 / 3 by positivity)]

/-- All numerical constants are chosen before the coefficient, graph and Holder representative. -/
theorem exists_holder_gradient_morrey_bound_with_forcing
    (ellipticity exponent holderConstant : ℝ)
    (hellipticity : 0 < ellipticity) (hexponent : 0 < exponent)
    (hholderConstant : 0 ≤ holderConstant) :
    ∃ constant ≥ (0 : ℝ),
      ∀ (domain : Opens (EuclideanSpace ℝ (Fin 3))) (graph : H1amb (domain : Set (EuclideanSpace ℝ (Fin 3)))),
      graph ∈ W12 (domain : Set (EuclideanSpace ℝ (Fin 3))) →
      ∀ (coefficient : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (flux forcing : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (domain : Set (EuclideanSpace ℝ (Fin 3))))),
      (∀ᵐ point ∂volume.restrict (domain : Set (EuclideanSpace ℝ (Fin 3))), ∀ vector,
        ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector) →
      (∀ᵐ point ∂volume.restrict (domain : Set (EuclideanSpace ℝ (Fin 3))), ‖coefficient point‖ ≤ 1) →
      (flux =ᵐ[volume.restrict (domain : Set (EuclideanSpace ℝ (Fin 3)))] fun point =>
        coefficient point (vectorOfClasses (fun row => graph row.succ) point) - forcing point) →
      (∀ test : H01 (domain : Set (EuclideanSpace ℝ (Fin 3))),
        inner ℝ flux (vectorOfClasses (fun row => (test : H1amb (domain : Set (EuclideanSpace ℝ (Fin 3)))) row.succ)) = 0) →
      ∀ representative : EuclideanSpace ℝ (Fin 3) → ℝ,
      (representative =ᵐ[volume.restrict (domain : Set (EuclideanSpace ℝ (Fin 3)))] graph 0) →
      (∀ x ∈ domain, ∀ y ∈ domain,
        |representative y - representative x| ≤ holderConstant * dist y x ^ exponent) →
      ∀ center ∈ domain, ∀ radius : ℝ, 0 < radius → ball center (2 * radius) ⊆ domain →
        (∫ point in ball center radius,
          ‖vectorOfClasses (fun row => graph row.succ) point‖ ^ 2) ≤
            constant * radius ^ (1 + 2 * exponent) +
              (2 / ellipticity) * (1 / ellipticity + 1) *
                (∫ point in ball center (2 * radius), ‖forcing point‖ ^ 2) := by
  obtain ⟨cutoffConstant, hcutoffConstant, hcutoffExists⟩ :=
    DeGiorgi.exists_ball_test_gradient_bound
  let constant := (2 / ellipticity) * (4 / ellipticity + 1) *
    (8 * (Real.pi * 4 / 3) * cutoffConstant ^ 2) * holderConstant ^ 2 *
      (2 : ℝ) ^ (2 * exponent)
  have hconstant : 0 ≤ constant := by dsimp only [constant]; positivity
  refine ⟨constant, hconstant, ?_⟩
  intro domain graph hgraph coefficient flux forcing hcoercive hbound hflux hweak representative
    hrepresentative hholder center hcenter radius hradius hsubset
  let small := ball center (2 * radius)
  letI : IsFiniteMeasure (volume.restrict small) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono ball_subset_closedBall).trans_lt
      (isCompact_closedBall center (2 * radius)).measure_lt_top⟩
  obtain ⟨restrictedGraph, restrictedFlux, restrictedForcing, hrestrictedGraph, hcomponents,
    hrestrictedForcing, hrestrictedCoercive, hrestrictedBound, hrestrictedFlux, hrestrictedWeak⟩ :=
    exists_restricted_elliptic_equation domain.isOpen.measurableSet isOpen_ball.measurableSet
      hsubset graph hgraph coefficient flux forcing ellipticity 1
      hcoercive hbound hflux hweak
  let shifted := affineGraph restrictedGraph 1 (-representative center)
  have hshifted : shifted ∈ W12 small :=
    affineGraph_mem_W12 isOpen_ball hrestrictedGraph 1 (-representative center)
  have hshiftedValue := affineGraph_zero_ae restrictedGraph 1 (-representative center)
  have hshiftedGradient : vectorOfClasses (fun row => shifted row.succ) =
      vectorOfClasses (fun row => restrictedGraph row.succ) := by
    congr 1
    funext row
    simp only [shifted, affineGraph_successor, one_smul]
  have hshiftedEquation := affine_graph_weak_equation restrictedGraph coefficient restrictedFlux
    restrictedForcing
    hrestrictedFlux hrestrictedWeak 1 (-representative center)
  have hshiftedFlux : restrictedFlux =ᵐ[volume.restrict small] fun point =>
      coefficient point (vectorOfClasses (fun row => shifted row.succ) point) -
        restrictedForcing point := by
    simpa only [one_smul, shifted] using hshiftedEquation.1
  have hshiftedWeak : ∀ test : H01 small,
      inner ℝ restrictedFlux (vectorOfClasses (fun row => (test : H1amb small) row.succ)) = 0 := by
    simpa only [one_smul] using hshiftedEquation.2
  have hvalueBound : ∀ᵐ point ∂volume.restrict small,
      |shifted 0 point| ≤ holderConstant * (2 * radius) ^ exponent := by
    filter_upwards [hshiftedValue, hcomponents 0,
      ae_restrict_of_ae_restrict_of_subset hsubset hrepresentative,
      ae_restrict_mem isOpen_ball.measurableSet] with point hvalue hcomponent hrep hpoint
    change point ∈ ball center (2 * radius) at hpoint
    have hdist : dist point center ≤ 2 * radius := (mem_ball.mp hpoint).le
    have hlocal := hholder center hcenter point (hsubset hpoint)
    rw [hvalue, one_mul, hcomponent, ← hrep]
    simpa only [sub_eq_add_neg] using hlocal.trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hdist hexponent.le) hholderConstant)
  obtain ⟨cutoff, hcutoff, hcutoffBounds, hone, hcutoffGradient⟩ :=
    hcutoffExists center hradius.le (show radius < 2 * radius by linarith)
  have henergy := weak_divergence_cutoff_energy
    isOpen_ball shifted hshifted coefficient restrictedFlux restrictedForcing
    ellipticity 1 hellipticity zero_le_one hrestrictedCoercive hrestrictedBound
    hshiftedFlux hshiftedWeak hcutoff
  have hcutoffTop : MemLp cutoff ∞ (volume.restrict small) :=
    memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun point => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hcutoffBounds point).1]
        exact (hcutoffBounds point).2)
  have hgradientMem : MemLp (gradient cutoff) ∞ (volume.restrict small) :=
    memLp_top_of_bound
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        (hcutoff.contDiff.continuous_fderiv (by simp))).aestronglyMeasurable)
      (cutoffConstant / radius) (Eventually.of_forall fun point => by
        simpa only [show 2 * radius - radius = radius by ring] using hcutoffGradient point)
  have hproductMem : MemLp (fun point => shifted 0 point • gradient cutoff point)
      2 (volume.restrict small) := (Lp.memLp (shifted 0)).smul hgradientMem
  have hvalueProduct : Integrable (fun point => shifted 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2)
      (volume.restrict small) := by
    simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hproductMem.aestronglyMeasurable).mp hproductMem
  have hvalueEnergy : (∫ point in small, shifted 0 point ^ 2 * ‖gradient cutoff point‖ ^ 2) ≤
      (holderConstant * (2 * radius) ^ exponent) ^ 2 *
        (∫ point in small, ‖gradient cutoff point‖ ^ 2) := by
    have hmem : MemLp (gradient cutoff) 2 (volume.restrict small) :=
      hgradientMem.mono_exponent (by norm_num)
    have hsquare := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    rw [← integral_const_mul]
    apply integral_mono_ae hvalueProduct (hsquare.const_mul _)
    filter_upwards [hvalueBound] with point hpoint
    exact mul_le_mul_of_nonneg_right (by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (shifted 0 point)) hpoint 2)
      (sq_nonneg _)
  have hforcingEnergy : (∫ point in small, cutoff point ^ 2 * ‖restrictedForcing point‖ ^ 2) ≤
      ∫ point in small, ‖forcing point‖ ^ 2 := by
    have hmem : MemLp (fun point => cutoff point • restrictedForcing point) 2
        (volume.restrict small) := hcutoffTop.smul (Lp.memLp restrictedForcing)
    have hintegrable : Integrable (fun point => cutoff point ^ 2 * ‖restrictedForcing point‖ ^ 2)
        (volume.restrict small) := by
      simpa only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
        (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
    have hforcingMem := (Lp.memLp forcing).mono_measure (Measure.restrict_mono hsubset le_rfl)
    apply integral_mono_ae hintegrable
      ((memLp_two_iff_integrable_sq_norm hforcingMem.aestronglyMeasurable).mp hforcingMem)
    filter_upwards [hrestrictedForcing] with point hpoint
    rw [hpoint]
    exact (mul_le_mul_of_nonneg_right (show cutoff point ^ 2 ≤ 1 by
      nlinarith [(hcutoffBounds point).1, (hcutoffBounds point).2]) (sq_nonneg _)).trans_eq (one_mul _)
  have hgradientIntegral : (∫ point in small, ‖gradient cutoff point‖ ^ 2) ≤
      8 * (Real.pi * 4 / 3) * cutoffConstant ^ 2 * radius := by
    have hcontinuous : Continuous (gradient cutoff) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
        (hcutoff.contDiff.continuous_fderiv (by simp))
    have hsupport : HasCompactSupport (gradient cutoff) :=
      (hcutoff.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_left
        (g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm) (map_zero _)
    have hintegrable : IntegrableOn (fun point => ‖gradient cutoff point‖ ^ 2) small volume :=
      ((hcontinuous.norm.pow 2).integrable_of_hasCompactSupport
        (hsupport.comp_left (g := fun v : EuclideanSpace ℝ (Fin 3) => ‖v‖ ^ 2) (show ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 0 by simp))).integrableOn
    have hpointwise (point : EuclideanSpace ℝ (Fin 3)) :
        ‖gradient cutoff point‖ ^ 2 ≤ (cutoffConstant / radius) ^ 2 := by
      have hpoint := hcutoffGradient point
      rw [show 2 * radius - radius = radius by ring] at hpoint
      exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg hcutoffConstant hradius.le)).mpr hpoint
    calc
      _ ≤ ∫ _point in small, (cutoffConstant / radius) ^ 2 :=
        integral_mono_ae hintegrable (integrable_const _)
          (Eventually.of_forall hpointwise)
      _ = _ := by
        rw [setIntegral_const]
        change volume.real (ball center (2 * radius)) * (cutoffConstant / radius) ^ 2 = _
        rw [volume_ball_three center (show 0 < 2 * radius by positivity)]
        field_simp [hradius.ne'] <;> ring
  have hgradients : vectorOfClasses (fun row => shifted row.succ) =ᵐ[volume.restrict small]
      vectorOfClasses (fun row => graph row.succ) := by
    rw [hshiftedGradient]
    filter_upwards [vectorOfClasses_ae (fun row => restrictedGraph row.succ),
      ae_restrict_of_ae_restrict_of_subset hsubset (vectorOfClasses_ae (fun row => graph row.succ)),
      ae_all_iff.mpr (fun row : Fin 3 => hcomponents row.succ)] with point hnew hold hrows
    rw [hnew, hold]
    ext row
    exact hrows row
  have hinner : ball center radius ⊆ small := ball_subset_ball (by linarith)
  have hweighted : IntegrableOn (fun point => cutoff point ^ 2 *
      ‖vectorOfClasses (fun row => shifted row.succ) point‖ ^ 2) small volume := by
    have hcutoffTop : MemLp cutoff ∞ (volume.restrict small) :=
      memLp_top_of_bound hcutoff.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun point => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hcutoffBounds point).1]
          exact (hcutoffBounds point).2)
    have hproduct : MemLp
        (fun point => cutoff point • vectorOfClasses (fun row => shifted row.succ) point)
        2 (volume.restrict small) := hcutoffTop.smul
      (Lp.memLp (vectorOfClasses (fun row => shifted row.succ)))
    have hint := (memLp_two_iff_integrable_sq_norm hproduct.aestronglyMeasurable).mp hproduct
    simpa only [IntegrableOn, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using hint
  have hinnerEnergy : (∫ point in ball center radius,
      ‖vectorOfClasses (fun row => graph row.succ) point‖ ^ 2) ≤
      ∫ point in small, cutoff point ^ 2 *
        ‖vectorOfClasses (fun row => shifted row.succ) point‖ ^ 2 := by
    calc
      _ = ∫ point in ball center radius, cutoff point ^ 2 *
          ‖vectorOfClasses (fun row => shifted row.succ) point‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hinner hgradients,
          ae_restrict_mem isOpen_ball.measurableSet] with point hgradient hpoint
        rw [hone (ball_subset_closedBall hpoint), hgradient]
        simp only [Pi.one_apply, one_pow, one_mul]
      _ ≤ _ := integral_mono_measure (Measure.restrict_mono hinner le_rfl)
        (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hweighted
  have hpower : ((2 * radius) ^ exponent) ^ 2 =
      (2 : ℝ) ^ (2 * exponent) * radius ^ (2 * exponent) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hradius.le, mul_pow,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) exponent 2,
      ← Real.rpow_mul_natCast hradius.le exponent 2]
    congr 2 <;> ring
  have hright : (4 / ellipticity + 1) * (holderConstant * (2 * radius) ^ exponent) ^ 2 *
      (8 * (Real.pi * 4 / 3) * cutoffConstant ^ 2 * radius) =
        (ellipticity / 2) * (constant * radius ^ (1 + 2 * exponent)) := by
    rw [mul_pow, hpower, Real.rpow_add hradius, Real.rpow_one]
    dsimp only [constant]
    field_simp [hellipticity.ne'] <;> ring
  have hfirst := (hvalueEnergy.trans (mul_le_mul_of_nonneg_left hgradientIntegral
    (sq_nonneg (holderConstant * (2 * radius) ^ exponent))))
  have hweightedEnergy := henergy.trans (add_le_add
    (mul_le_mul_of_nonneg_left hfirst (by positivity))
    (mul_le_mul_of_nonneg_left hforcingEnergy (by positivity)))
  simp only [one_pow, mul_one] at hweightedEnergy
  rw [mul_assoc] at hright
  rw [hright] at hweightedEnergy
  have hfinal : (ellipticity / 2) * (∫ point in small, cutoff point ^ 2 *
      ‖vectorOfClasses (fun row => shifted row.succ) point‖ ^ 2) ≤
      (ellipticity / 2) * (constant * radius ^ (1 + 2 * exponent) +
        (2 / ellipticity) * (1 / ellipticity + 1) *
          (∫ point in small, ‖forcing point‖ ^ 2)) := by
    convert hweightedEnergy using 1 <;> field_simp [hellipticity.ne'] <;> ring
  have hcancel := (mul_le_mul_iff_right₀ (half_pos hellipticity)).mp hfinal
  exact hinnerEnergy.trans hcancel

end

end JSPPenrose.NonlinearEvans
