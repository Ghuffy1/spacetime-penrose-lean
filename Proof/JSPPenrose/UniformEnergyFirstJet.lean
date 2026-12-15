module

public import JSPPenrose.UniformNondivergenceThirdEnergy
public import JSPPenrose.ScalarH3FirstJetBound

/-!
The fixed-ball third-derivative energy bounds yield an actual uniform
first derivative and its one-half Hölder modulus on the smaller ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

theorem scalar_square_le_hessianSquare (function : SpatialPoint → ℝ)
    (row column : SpatialIndex) (point : SpatialPoint) :
    (partialD row (partialD column function) point) ^ 2 ≤ hessianSquare function point := by
  change (partialD row (partialD column function) point) ^ 2 ≤
    ∑ first : SpatialIndex, ∑ second : SpatialIndex,
      (partialD first (partialD second function) point) ^ 2
  apply (Finset.single_le_sum
    (f := fun second : SpatialIndex => (partialD row (partialD second function) point) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ column)).trans
  exact Finset.single_le_sum
    (f := fun first : SpatialIndex => ∑ second : SpatialIndex,
      (partialD first (partialD second function) point) ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ row)

theorem eLpNorm_two_le_of_square_integral
    {function : SpatialPoint → ℝ} {region : Set SpatialPoint}
    (hmem : MemLp function 2 (volume.restrict region)) (bound : ℝ≥0)
    (hbound : (∫ point in region, function point ^ 2) ≤ (bound : ℝ) ^ 2) :
    eLpNorm function 2 (volume.restrict region) ≤ (bound : ℝ≥0∞) := by
  have hnorm : ‖hmem.toLp function‖ ≤ (bound : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) bound.coe_nonneg).mp
    rwa [lp_norm_sq_eq_integral_sq]
  have htoReal : (eLpNorm function 2 (volume.restrict region)).toReal ≤ (bound : ℝ) := by
    simpa only [Lp.norm_toLp] using hnorm
  apply (ENNReal.toReal_le_toReal hmem.eLpNorm_ne_top ENNReal.coe_ne_top).mp
  simpa only [ENNReal.coe_toReal] using htoReal

theorem exists_uniform_first_derivative_of_energies :
    ∃ embeddingConstant ≥ (0 : ℝ), ∀ (function : SpatialPoint → ℝ)
      (valueBound gradientEnergy hessianEnergy thirdEnergy : ℝ),
      0 ≤ valueBound → 0 ≤ gradientEnergy → 0 ≤ hessianEnergy → 0 ≤ thirdEnergy →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ valueBound) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤ gradientEnergy →
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point) ≤ hessianEnergy →
      (∀ direction : SpatialIndex,
        (∫ point in closedBall (0 : SpatialPoint) 1,
          hessianSquare (partialD direction function) point) ≤ thirdEnergy) →
      let bound := Real.sqrt (1 + valueBound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) +
        gradientEnergy + hessianEnergy + thirdEnergy)
      (∀ point ∈ closedBall (0 : SpatialPoint) (1 / 2),
        ‖fderiv ℝ function point‖ ≤ embeddingConstant * bound) ∧
      ∀ first ∈ closedBall (0 : SpatialPoint) (1 / 2),
        ∀ last ∈ closedBall (0 : SpatialPoint) (1 / 2),
          dist (fderiv ℝ function first) (fderiv ℝ function last) ≤
            embeddingConstant * bound * dist first last ^ (1 / 2 : ℝ) := by
  obtain ⟨embeddingConstant, hembeddingConstant, hembedding⟩ :=
    exists_uniform_firstJet_bound_of_third_weak_derivatives (0 : SpatialPoint)
      (radius := 1 / 2) (outerRadius := 1) (by norm_num) (by norm_num)
  refine ⟨embeddingConstant, hembeddingConstant, ?_⟩
  intro function valueBound gradientEnergy hessianEnergy thirdEnergy hvalueBound hgradientEnergy
    hhessianEnergy hthirdEnergy hsmooth hvalue hgradient hhessian hthird
  let commonSquare := 1 + valueBound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) +
    gradientEnergy + hessianEnergy + thirdEnergy
  have hcommonSquare : 0 ≤ commonSquare := by dsimp [commonSquare]; positivity
  let bound : ℝ≥0 := ⟨Real.sqrt commonSquare, Real.sqrt_nonneg _⟩
  have hboundSquare : (bound : ℝ) ^ 2 = commonSquare := Real.sq_sqrt hcommonSquare
  have hclosedSubset : closedBall (0 : SpatialPoint) 1 ⊆ closedBall (0 : SpatialPoint) 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hfunction : ContDiffOn ℝ 1 function (ball (0 : SpatialPoint) 1) :=
    fun point hpoint => ((hsmooth point (hclosedSubset (ball_subset_closedBall hpoint))).of_le
      (by simp)).contDiffWithinAt
  have hfirstSmooth (index : SpatialIndex) : ∀ point ∈ closedBall (0 : SpatialPoint) 1,
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD index function) point := by
    intro point hpoint
    exact ((hsmooth point (hclosedSubset hpoint)).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).clm_apply contDiffAt_const
  have hsecondSmooth (first second : SpatialIndex) : ∀ point ∈ closedBall (0 : SpatialPoint) 1,
      ContDiffAt ℝ (⊤ : ℕ∞) (partialD second (partialD first function)) point := by
    intro point hpoint
    exact ((hfirstSmooth first point hpoint).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).clm_apply contDiffAt_const
  have hthirdSmooth (first second direction : SpatialIndex) :
      ∀ point ∈ closedBall (0 : SpatialPoint) 1,
        ContDiffAt ℝ (⊤ : ℕ∞) (partialD direction (partialD second (partialD first function))) point := by
    intro point hpoint
    exact ((hsecondSmooth first second point hpoint).fderiv_right (m := (⊤ : ℕ∞))
      (by simp)).clm_apply contDiffAt_const
  have hcontinuous : ContinuousOn function (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hsmooth point (hclosedSubset hpoint)).continuousAt.continuousWithinAt
  have hfirstContinuous (index : SpatialIndex) : ContinuousOn (partialD index function)
      (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hfirstSmooth index point hpoint).continuousAt.continuousWithinAt
  have hsecondContinuous (first second : SpatialIndex) :
      ContinuousOn (partialD second (partialD first function)) (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hsecondSmooth first second point hpoint).continuousAt.continuousWithinAt
  have hthirdContinuous (first second direction : SpatialIndex) :
      ContinuousOn (partialD direction (partialD second (partialD first function)))
        (closedBall (0 : SpatialPoint) 1) :=
    fun point hpoint => (hthirdSmooth first second direction point hpoint).continuousAt.continuousWithinAt
  have hmem : MemLp function 2 (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall hcontinuous
  have hfirstMem (index : SpatialIndex) : MemLp (partialD index function) 2
      (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (hfirstContinuous index)
  have hsecondMem (first second : SpatialIndex) : MemLp (partialD second (partialD first function)) 2
      (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (hsecondContinuous first second)
  have hthirdMem (first second direction : SpatialIndex) :
      MemLp (partialD direction (partialD second (partialD first function))) 2
        (volume.restrict (ball (0 : SpatialPoint) 1)) :=
    memLp_two_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall _ _)
      ball_subset_closedBall (hthirdContinuous first second direction)
  have hgradientContinuous : ContinuousOn (gradient function) (closedBall (0 : SpatialPoint) (7 / 4)) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      ((hsmooth point (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))).continuousAt.continuousWithinAt
  have hgradientIntegrable : IntegrableOn (fun point => ‖gradient function point‖ ^ 2)
      (closedBall (0 : SpatialPoint) (7 / 4)) volume :=
    (hgradientContinuous.norm.pow 2).integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  have hhessianContinuous : ContinuousOn (hessianSquare function) (closedBall (0 : SpatialPoint) (3 / 2)) := by
    apply continuousOn_finsetSum
    intro row _
    apply continuousOn_finsetSum
    intro column _
    intro point hpoint
    have hpointTwo := closedBall_subset_closedBall (by norm_num : (3 / 2 : ℝ) ≤ 2) hpoint
    have hfirst : ContDiffAt ℝ (⊤ : ℕ∞) (partialD column function) point :=
      ((hsmooth point hpointTwo).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const
    exact (((hfirst.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const).continuousAt.pow
      2).continuousWithinAt
  have hhessianIntegrable : IntegrableOn (hessianSquare function)
      (closedBall (0 : SpatialPoint) (3 / 2)) volume :=
    hhessianContinuous.integrableOn_compact (μ := volume) (isCompact_closedBall _ _)
  have hthirdIntegrable (index : SpatialIndex) : IntegrableOn
      (hessianSquare (partialD index function)) (closedBall (0 : SpatialPoint) 1) :=
    (continuousOn_finsetSum Finset.univ fun row _ => continuousOn_finsetSum Finset.univ fun column _ =>
      (hthirdContinuous index column row).pow 2).integrableOn_compact (isCompact_closedBall _ _)
  have hgradientSmall : (∫ point in ball (0 : SpatialPoint) 1, ‖gradient function point‖ ^ 2) ≤ gradientEnergy :=
    (setIntegral_mono_set hgradientIntegrable (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun point hpoint =>
        closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hpoint))).trans hgradient
  have hhessianSmall : (∫ point in ball (0 : SpatialPoint) 1, hessianSquare function point) ≤ hessianEnergy :=
    (setIntegral_mono_set hhessianIntegrable (Eventually.of_forall fun _ => hessianSquare_nonnegative _ _)
      (Eventually.of_forall fun point hpoint =>
        closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hpoint))).trans hhessian
  have hthirdSmall (index : SpatialIndex) :
      (∫ point in ball (0 : SpatialPoint) 1, hessianSquare (partialD index function) point) ≤ thirdEnergy :=
    (setIntegral_mono_set (hthirdIntegrable index) (Eventually.of_forall fun _ => hessianSquare_nonnegative _ _)
      (Eventually.of_forall fun point hpoint => ball_subset_closedBall hpoint)).trans (hthird index)
  have hvalueSmall : (∫ point in ball (0 : SpatialPoint) 1, function point ^ 2) ≤
      valueBound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) := by
    apply le_trans (setIntegral_mono_set ((hcontinuous.pow 2).integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun point hpoint => ball_subset_closedBall hpoint))
    exact integral_value_square_of_bound function _ (isCompact_closedBall _ _)
      hcontinuous valueBound hvalueBound (fun point hpoint => hvalue point (hclosedSubset hpoint))
  have hvalueELp : eLpNorm function 2 (volume.restrict (ball (0 : SpatialPoint) 1)) ≤ (bound : ℝ≥0∞) := by
    apply eLpNorm_two_le_of_square_integral hmem bound
    rw [hboundSquare]
    dsimp [commonSquare]
    linarith
  have hfirstELp (index : SpatialIndex) : eLpNorm (partialD index function) 2
      (volume.restrict (ball (0 : SpatialPoint) 1)) ≤ (bound : ℝ≥0∞) := by
    apply eLpNorm_two_le_of_square_integral (hfirstMem index) bound
    have hcomponent := setIntegral_mono_on (hfirstMem index).integrable_sq
      (hgradientIntegrable.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
      isOpen_ball.measurableSet (fun point _ => partial_sq_le_gradient_sq function index point)
    rw [hboundSquare]
    dsimp [commonSquare]
    have hvalueNonnegative : 0 ≤ valueBound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) := by positivity
    linarith
  have hsecondELp (first second : SpatialIndex) :
      eLpNorm (partialD second (partialD first function)) 2
        (volume.restrict (ball (0 : SpatialPoint) 1)) ≤ (bound : ℝ≥0∞) := by
    apply eLpNorm_two_le_of_square_integral (hsecondMem first second) bound
    have hcomponent := setIntegral_mono_on (hsecondMem first second).integrable_sq
      (hhessianIntegrable.mono_set (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))))
      isOpen_ball.measurableSet (fun point _ => scalar_square_le_hessianSquare function second first point)
    rw [hboundSquare]
    dsimp [commonSquare]
    have hvalueNonnegative : 0 ≤ valueBound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) := by positivity
    linarith
  have hthirdELp (first second direction : SpatialIndex) :
      eLpNorm (partialD direction (partialD second (partialD first function))) 2
        (volume.restrict (ball (0 : SpatialPoint) 1)) ≤ (bound : ℝ≥0∞) := by
    apply eLpNorm_two_le_of_square_integral (hthirdMem first second direction) bound
    have hcomponent := setIntegral_mono_on (hthirdMem first second direction).integrable_sq
      ((hthirdIntegrable first).mono_set ball_subset_closedBall) isOpen_ball.measurableSet
      (fun point _ => scalar_square_le_hessianSquare (partialD first function) direction second point)
    rw [hboundSquare]
    dsimp [commonSquare]
    have hvalueNonnegative : 0 ≤ valueBound ^ 2 * volume.real (closedBall (0 : SpatialPoint) 1) := by positivity
    linarith [hthirdSmall first]
  have hweakFirst (index : SpatialIndex) : HasWeakGradOn (ball (0 : SpatialPoint) 1)
      (partialD index function) (fun second => partialD second (partialD index function)) :=
    hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball
      (fun point hpoint => ((hfirstSmooth index point (ball_subset_closedBall hpoint)).of_le
        (by simp)).contDiffWithinAt)
  have hweakSecond (first second : SpatialIndex) : HasWeakGradOn (ball (0 : SpatialPoint) 1)
      (partialD second (partialD first function))
      (fun direction => partialD direction (partialD second (partialD first function))) :=
    hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball
      (fun point hpoint => ((hsecondSmooth first second point (ball_subset_closedBall hpoint)).of_le
        (by simp)).contDiffWithinAt)
  obtain ⟨hjet, hholder⟩ := hembedding function hfunction
    (fun first second => partialD second (partialD first function))
    (fun first second direction => partialD direction (partialD second (partialD first function)))
    hweakFirst hweakSecond hmem hfirstMem hsecondMem hthirdMem bound
    hvalueELp hfirstELp hsecondELp hthirdELp
  have hwithin (point : SpatialPoint) (hpoint : point ∈ closedBall (0 : SpatialPoint) (1 / 2)) :
      fderivWithin ℝ function (closedBall (0 : SpatialPoint) (1 / 2)) point = fderiv ℝ function point := by
    have hdiff := (hsmooth point (closedBall_subset_closedBall (by norm_num) hpoint)).differentiableAt (by simp)
    have hunique : UniqueDiffOn ℝ (closedBall (0 : SpatialPoint) (1 / 2)) := by
      apply uniqueDiffOn_convex (convex_closedBall _ _)
      exact ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (by norm_num))⟩
    exact hdiff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hunique point hpoint)
  constructor
  · intro point hpoint
    have h := hjet point hpoint
    change max ‖function point‖ ‖fderivWithin ℝ function (closedBall (0 : SpatialPoint) (1 / 2)) point‖ ≤ _ at h
    rw [hwithin point hpoint] at h
    exact (le_max_right _ _).trans h
  · intro first hfirst last hlast
    simpa only [hwithin first hfirst, hwithin last hlast, bound, commonSquare, NNReal.toReal] using
      hholder first hfirst last hlast

end

end JSPPenrose.CompactFlatHessian
