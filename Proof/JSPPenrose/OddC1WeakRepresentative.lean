module
public import JSPPenrose.MatrixGradientFlux
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.BoundedDirichletDivergence
public import JSPPenrose.OddAffineWeakReflection
public import JSPPenrose.NonlinearLocalC1
public import JSPPenrose.ArtificialDirichletTrace

/-! C1 upper vector data and a bounded scalar load give a C1 representative
of the original upper H01 solution through its actual odd reflection. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section
open scoped NNReal
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection NonlinearEvans ViscousJangReflection

theorem exists_C1_odd_representative_of_c1_upper_equation
    (normal : SpatialIndex) (outerRadius radius : ℝ)
    (hradius : 0 < radius) (hradii : radius ≤ outerRadius)
    (coefficient : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (hcoefficient : Measurable coefficient)
    (ellipticity coefficientBound : ℝ) (hellipticity : 0 < ellipticity)
    (hcoefficientBound : 0 ≤ coefficientBound)
    (hcoefficientNorm : ∀ point ∈ closedBall (0 : SpatialPoint) radius, 0 ≤ point normal →
      ‖coefficient point‖ ≤ coefficientBound)
    (hcoercive : ∀ point ∈ closedBall (0 : SpatialPoint) radius, 0 ≤ point normal →
      ∀ vector, ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (coefficient point vector) vector)
    (principalLip : ℝ≥0)
    (hlipschitz : LipschitzOnWith principalLip (reflectedCoefficient normal coefficient)
      (closedBall (0 : SpatialPoint) radius))
    (drift : SpatialPoint → SpatialPoint) (hdrift : Measurable drift)
    (driftBound : ℝ) (hdriftBound : 0 ≤ driftBound)
    (hdriftNorm : ∀ point ∈ ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
      ‖drift point‖ ≤ driftBound)
    (hdriftC1 : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 drift (closedUpperHalfSpace normal) point)
    (graph : H1amb (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (hgraph : graph ∈ H01 (ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal))
    (forcing : L2D (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal))
    (sourceBound : ℝ) (hsourceBound : 0 ≤ sourceBound)
    (hforcing : ∀ᵐ point ∂volume.restrict
      (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal), |forcing point| ≤ sourceBound)
    (hequation : ∀ test : SpatialPoint → ℝ,
      IsTestFn (ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal) test →
        (∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
          inner ℝ (coefficient point (vectorOfClasses (fun row => graph row.succ) point) +
            drift point) (gradient test point)) =
          ∫ point in ball (0 : SpatialPoint) radius ∩ upperHalfSpace normal,
            forcing point * test point) :
    ∃ representative : SpatialPoint → ℝ,
      ContDiffOn ℝ 1 representative (ball (0 : SpatialPoint) (radius / 8)) ∧
      (representative =ᵐ[volume.restrict
        (ball (0 : SpatialPoint) (radius / 8) ∩ upperHalfSpace normal)] (graph 0 : SpatialPoint → ℝ)) ∧
      (∀ row, (fun point => partialD row representative point) =ᵐ[volume.restrict
        (ball (0 : SpatialPoint) (radius / 8) ∩ upperHalfSpace normal)] graph row.succ) ∧
      (∀ point ∈ ball (0 : SpatialPoint) (radius / 8), point normal = 0 → representative point = 0) ∧
      ∀ row, ∃ exponent > (0 : ℝ), ∃ constant ≥ (0 : ℝ),
        ∀ first ∈ ball (0 : SpatialPoint) (radius / 8),
        ∀ last ∈ ball (0 : SpatialPoint) (radius / 8),
          |partialD row representative last - partialD row representative first| ≤
            constant * dist last first ^ exponent := by
  let whole := ball (0 : SpatialPoint) radius
  let upper := whole ∩ upperHalfSpace normal
  let outer := ball (0 : SpatialPoint) outerRadius ∩ upperHalfSpace normal
  have houter : MeasurableSet outer :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  have hupper : MeasurableSet upper :=
    isOpen_ball.measurableSet.inter (measurableSet_upperHalfSpace normal)
  obtain ⟨extension, extendedForcing, hextension, hextendedValue, hextendedDerivative,
      hextendedBound, hextendedEquation⟩ :=
    exists_odd_affine_weak_extension normal 0 (by simp) outerRadius radius hradii
      coefficient hcoefficient coefficientBound hcoefficientBound hcoefficientNorm
      drift hdrift driftBound hdriftBound hdriftNorm graph hgraph forcing sourceBound
      hsourceBound hforcing hequation
  obtain ⟨divergence, divergenceBound, hdivergenceBound, hdivergence, hdivergenceEquation⟩ :=
    exists_bounded_dirichlet_source_divergence normal radius drift hdriftC1
  let reflected := reflectedCoefficient normal coefficient
  let reflectedDrift := oddVector normal (upper.indicator drift)
  have hreflected : Measurable reflected := reflectedCoefficient_measurable normal coefficient hcoefficient
  have hreflectedDrift : Measurable reflectedDrift :=
    oddVector_measurable normal _ (hdrift.indicator hupper)
  have hnorm (point : SpatialPoint) (hp : point ∈ closedBall (0 : SpatialPoint) radius) :
      ‖reflected point‖ ≤ coefficientBound := by
    by_cases hn : 0 ≤ point normal
    · simpa only [reflected, reflectedCoefficient, if_pos hn] using hcoefficientNorm point hp hn
    · have hreflect : reflection normal point ∈ closedBall (0 : SpatialPoint) radius := by
        simpa only [mem_closedBall, dist_zero_right, (reflection normal).norm_map] using hp
      have hpositive : 0 ≤ reflection normal point normal := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr (le_of_not_ge hn)
      simpa only [reflected, reflectedCoefficient, if_neg hn] using
        (norm_conjugateCoefficient_le normal _).trans (hcoefficientNorm _ hreflect hpositive)
  have helliptic (point : SpatialPoint) (hp : point ∈ closedBall (0 : SpatialPoint) radius)
      (vector : SpatialPoint) :
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ (reflected point vector) vector := by
    by_cases hn : 0 ≤ point normal
    · simpa only [reflected, reflectedCoefficient, if_pos hn] using hcoercive point hp hn vector
    · have hreflect : reflection normal point ∈ closedBall (0 : SpatialPoint) radius := by
        simpa only [mem_closedBall, dist_zero_right, (reflection normal).norm_map] using hp
      have hpositive : 0 ≤ reflection normal point normal := by
        rw [reflection_apply_normal]
        exact neg_nonneg.mpr (le_of_not_ge hn)
      simpa only [reflected, reflectedCoefficient, if_neg hn] using
        conjugateCoefficient_coercive normal _ ellipticity (hcoercive _ hreflect hpositive) vector
  letI : IsFiniteMeasure (volume.restrict whole) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hprincipalMem : MemLp (fun point => reflected point
      (vectorOfClasses (fun row => extension row.succ) point)) 2 (volume.restrict whole) := by
    apply (Lp.memLp (vectorOfClasses (fun row => extension row.succ))).of_le_mul
      (c := coefficientBound)
      ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hreflected.aestronglyMeasurable.prodMk
          (Lp.memLp (vectorOfClasses (fun row => extension row.succ))).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with point hp
    exact ((reflected point).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hnorm point (ball_subset_closedBall hp)) (norm_nonneg _))
  have hdriftMem : MemLp reflectedDrift 2 (volume.restrict whole) :=
    MemLp.of_bound hreflectedDrift.aestronglyMeasurable driftBound
      (Eventually.of_forall (oddVector_indicator_bound normal upper drift driftBound hdriftBound hdriftNorm))
  let fullSource := extendedForcing + divergence
  have hfullBound : ∀ᵐ point ∂volume.restrict whole,
      |fullSource point| ≤ sourceBound + divergenceBound := by
    filter_upwards [hextendedBound, hdivergence, Lp.coeFn_add extendedForcing divergence]
      with point hf hd ha
    rw [ha, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add hf hd)
  have hfullEquation (test : SpatialPoint → ℝ) (htest : IsTestFn whole test) :
      (∫ point in whole, inner ℝ (reflected point
        (vectorOfClasses (fun row => extension row.succ) point)) (gradient test point)) =
        ∫ point in whole, fullSource point * test point := by
    let principalClass := hprincipalMem.toLp (fun point => reflected point
      (vectorOfClasses (fun row => extension row.succ) point))
    let driftClass := hdriftMem.toLp reflectedDrift
    have htestMem := JSPPenrose.NonlinearEvans.test_gradient_memLp_two htest
    let testClass := htestMem.toLp (gradient test)
    have hprincipalIntegral : Integrable (fun point => inner ℝ (reflected point
        (vectorOfClasses (fun row => extension row.succ) point)) (gradient test point))
        (volume.restrict whole) := by
      apply (L2.integrable_inner (𝕜 := ℝ) principalClass testClass).congr
      filter_upwards [hprincipalMem.coeFn_toLp, htestMem.coeFn_toLp] with point hp ht
      rw [hp, ht]
    have hdriftIntegral : Integrable (fun point => inner ℝ (reflectedDrift point)
        (gradient test point)) (volume.restrict whole) := by
      apply (L2.integrable_inner (𝕜 := ℝ) driftClass testClass).congr
      filter_upwards [hdriftMem.coeFn_toLp, htestMem.coeFn_toLp] with point hd ht
      rw [hd, ht]
    have hsplit : (∫ point in whole, inner ℝ (reflected point
        (vectorOfClasses (fun row => extension row.succ) point) + reflectedDrift point)
        (gradient test point)) =
        (∫ point in whole, inner ℝ (reflected point
          (vectorOfClasses (fun row => extension row.succ) point)) (gradient test point)) +
        (∫ point in whole, inner ℝ (reflectedDrift point) (gradient test point)) := by
      simp_rw [inner_add_left]
      exact integral_add hprincipalIntegral hdriftIntegral
    have hdriftEquation : (∫ point in whole, inner ℝ (reflectedDrift point) (gradient test point)) =
        -(∫ point in whole, divergence point * test point) := by
      apply (integral_congr_ae ?_).trans (hdivergenceEquation test htest)
      exact (oddVector_upper_indicator_eq_dirichlet_ae normal radius drift).mono
        fun point hp => congrArg (fun v => inner ℝ v (gradient test point)) hp
    have hsourceIntegral : (∫ point in whole, fullSource point * test point) =
        (∫ point in whole, extendedForcing point * test point) +
          (∫ point in whole, divergence point * test point) := by
      calc
        _ = ∫ point in whole, extendedForcing point * test point + divergence point * test point := by
          apply integral_congr_ae
          exact (Lp.coeFn_add extendedForcing divergence).mono fun point hp => by
            simp only [fullSource, hp, Pi.add_apply, add_mul]
        _ = _ := integral_add ((Lp.memLp extendedForcing).integrable_mul htest.memLp)
          ((Lp.memLp divergence).integrable_mul htest.memLp)
    have h := hextendedEquation test htest
    rw [hsplit, hdriftEquation] at h
    linarith only [h, hsourceIntegral]
  have hflux : Measurable (Function.uncurry (fun point vector => reflected point vector)) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hreflected.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨representative, hC1, hvalue, hderivative, hholder⟩ :=
    exists_C1_representative_of_local_nonlinear_weak_equation 0 radius hradius
      (fun point vector => reflected point vector) hflux (fun _ _ => map_zero _)
      ellipticity coefficientBound principalLip hellipticity hcoefficientBound principalLip.coe_nonneg
      (fun point hp first second => by
        simpa only [map_sub] using helliptic point hp (first - second))
      (fun point hp first second => by
        rw [← map_sub]
        exact ((reflected point).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hnorm point hp) (norm_nonneg _)))
      (fun first hf second hs vector => by
        rw [← ContinuousLinearMap.sub_apply]
        apply ((reflected first - reflected second).le_opNorm vector).trans
        exact mul_le_mul_of_nonneg_right
          (by simpa only [dist_eq_norm] using hlipschitz.dist_le_mul first hf second hs)
          (norm_nonneg vector))
      extension hextension fullSource (sourceBound + divergenceBound)
      (add_nonneg hsourceBound hdivergenceBound) hfullBound hfullEquation
  have hinner : ball (0 : SpatialPoint) (radius / 8) ⊆ whole := ball_subset_ball (by linarith)
  have hinnerOuter : ball (0 : SpatialPoint) (radius / 8) ∩ upperHalfSpace normal ⊆ outer :=
    inter_subset_inter_left _ (hinner.trans (ball_subset_ball hradii))
  have hoddValue := hvalue.trans (ae_restrict_of_ae_restrict_of_subset hinner hextendedValue)
  refine ⟨representative, hC1, ?_, ?_, ?_, hholder⟩
  · exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddValue)
      (ae_restrict_of_ae_restrict_of_subset hinnerOuter
        (oddScalar_zeroExtension_ae_on_upper houter normal (fun _ hp => hp.2) (graph 0)))
  · intro row
    have hoddDerivative := (hderivative row).trans
      (ae_restrict_of_ae_restrict_of_subset hinner (hextendedDerivative row))
    exact Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hoddDerivative)
      (ae_restrict_of_ae_restrict_of_subset hinnerOuter
        (oddGradient_zeroExtension_ae_on_upper houter normal (fun _ hp => hp.2) graph row))
  · intro point hp hface
    exact continuous_representative_zero_on_face normal (radius / 8) _ representative
      hC1.continuousOn hoddValue hp hface

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
