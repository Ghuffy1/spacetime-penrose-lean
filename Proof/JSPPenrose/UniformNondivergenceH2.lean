module

public import JSPPenrose.UniformCutoffHessian

/-!
Fixed-ball energy estimates with all constants chosen before the
nondivergence coefficients and the smooth scalar.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

private def outerCutoff : ContDiffBump (0 : SpatialPoint) where
  rIn := 15 / 8
  rOut := 31 / 16
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def middleCutoff : ContDiffBump (0 : SpatialPoint) where
  rIn := 13 / 8
  rOut := 7 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem gradient_norm_sq_eq_sum (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    ‖gradient function point‖ ^ 2 =
      ∑ index : SpatialIndex, (partialD index function point) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro index _
  rw [gradient_coordinate_apply]
  rfl

theorem hessianSquare_nonnegative (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    0 ≤ hessianSquare function point :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem partial_gradient_sq_le_hessianSquare
    (function : SpatialPoint → ℝ) (index : SpatialIndex) (point : SpatialPoint) :
    ‖gradient (partialD index function) point‖ ^ 2 ≤ hessianSquare function point := by
  rw [gradient_norm_sq_eq_sum]
  change (∑ row : SpatialIndex, (partialD row (partialD index function) point) ^ 2) ≤
    ∑ row : SpatialIndex, ∑ column : SpatialIndex,
      (partialD row (partialD column function) point) ^ 2
  apply Finset.sum_le_sum
  intro row _
  exact Finset.single_le_sum
    (f := fun column : SpatialIndex => (partialD row (partialD column function) point) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ index)

theorem partial_sq_le_gradient_sq
    (function : SpatialPoint → ℝ) (index : SpatialIndex) (point : SpatialPoint) :
    (partialD index function point) ^ 2 ≤ ‖gradient function point‖ ^ 2 := by
  rw [gradient_norm_sq_eq_sum]
  exact Finset.single_le_sum
    (f := fun column : SpatialIndex => (partialD column function point) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ index)

theorem source_square_integral_of_growth
    (function source : SpatialPoint → ℝ) (compact : Set SpatialPoint)
    (hcompact : IsCompact compact) (hfunction : ∀ point ∈ compact, ContDiffAt ℝ 2 function point)
    (hsource : ContinuousOn source compact) (growth constant : ℝ)
    (hgrowth : 0 ≤ growth) (hconstant : 0 ≤ constant)
    (hsourceBound : ∀ point ∈ compact,
      |source point| ≤ growth * ‖gradient function point‖ + constant) :
    (∫ point in compact, source point ^ 2) ≤
      2 * growth ^ 2 * (∫ point in compact, ‖gradient function point‖ ^ 2) +
        2 * constant ^ 2 * (volume.real compact) := by
  have hgradient : ContinuousOn (gradient function) compact :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      (hfunction point hpoint)).continuousAt.continuousWithinAt
  have hsourceSquare := (hsource.pow 2).integrableOn_compact (μ := volume) hcompact
  have hgradientSquare := (hgradient.norm.pow 2).integrableOn_compact (μ := volume) hcompact
  change IntegrableOn (fun point => source point ^ 2) compact volume at hsourceSquare
  change IntegrableOn (fun point => ‖gradient function point‖ ^ 2) compact volume at hgradientSquare
  have hconstantIntegral : IntegrableOn (fun _ : SpatialPoint => (2 * constant ^ 2)) compact :=
    continuousOn_const.integrableOn_compact hcompact
  have hestimate := setIntegral_mono_on hsourceSquare
    ((hgradientSquare.const_mul (2 * growth ^ 2)).add hconstantIntegral)
    hcompact.measurableSet (fun point hpoint => source_square_le_of_linear_growth
      (source point) ‖gradient function point‖ growth constant (norm_nonneg _) hgrowth hconstant
      (hsourceBound point hpoint))
  change (∫ point in compact, source point ^ 2) ≤ ∫ point in compact,
    ((fun point : SpatialPoint => 2 * growth ^ 2 * ‖gradient function point‖ ^ 2) +
      (fun _ : SpatialPoint => 2 * constant ^ 2) : SpatialPoint → ℝ) point at hestimate
  rw [integral_add' (hgradientSquare.const_mul _) hconstantIntegral] at hestimate
  simpa only [integral_const_mul, setIntegral_const, smul_eq_mul,
    mul_comm (volume.real compact), mul_assoc] using hestimate

theorem integral_value_square_of_bound
    (function : SpatialPoint → ℝ) (compact : Set SpatialPoint) (hcompact : IsCompact compact)
    (hcontinuous : ContinuousOn function compact) (bound : ℝ) (hbound : 0 ≤ bound)
    (hvalue : ∀ point ∈ compact, |function point| ≤ bound) :
    (∫ point in compact, function point ^ 2) ≤ bound ^ 2 * volume.real compact := by
  have hconstant : IntegrableOn (fun _ : SpatialPoint => bound ^ 2) compact :=
    continuousOn_const.integrableOn_compact hcompact
  have hsquare := (hcontinuous.pow 2).integrableOn_compact (μ := volume) hcompact
  change IntegrableOn (fun point => function point ^ 2) compact volume at hsquare
  have hestimate := setIntegral_mono_on hsquare
    hconstant hcompact.measurableSet (fun point hpoint => by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (function point)) hbound).mpr
        (hvalue point hpoint))
  change (∫ point in compact, function point ^ 2) ≤
    ∫ _point in compact, bound ^ 2 at hestimate
  simpa only [setIntegral_const, smul_eq_mul, mul_comm (volume.real compact)] using hestimate

theorem exists_uniform_initial_gradient_bound (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) :
    ∃ energy ≥ (0 : ℝ), ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
      (function source : SpatialPoint → ℝ),
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 coefficient point) →
      ContinuousOn drift (closedBall (0 : SpatialPoint) 2) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 2 function point) →
      ContinuousOn source (closedBall (0 : SpatialPoint) 2) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ coefficient point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        |source point| ≤ bound * ‖gradient function point‖ + bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
          function point = source point) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤ energy := by
  let rawEnergy :=
    (((bound + bound + 9 * bound) ^ 2 / ellipticity + 1 / 2) *
        bound ^ 2 * (∫ point, outerCutoff point ^ 2) +
      (4 * bound ^ 2 / ellipticity) * bound ^ 2 *
        (∫ point, ‖gradient outerCutoff point‖ ^ 2) +
      (bound ^ 2 / 2) * (∫ point, outerCutoff point ^ 2)) / (ellipticity / 2)
  refine ⟨max rawEnergy 0, le_max_right _ _, ?_⟩
  intro coefficient drift function source hcoefficient hdrift hfunction hsource hcoercive
    hflux hcoefficientDerivative hdriftBound hsourceBound hvalue hequation
  have hsupport : tsupport outerCutoff ⊆ closedBall (0 : SpatialPoint) 2 := by
    rw [outerCutoff.tsupport_eq]
    exact closedBall_subset_closedBall (by norm_num [outerCutoff])
  have henergy := cutoff_gradient_energy_of_nondivergence coefficient drift function source outerCutoff
    outerCutoff.contDiff outerCutoff.hasCompactSupport
    (fun point hpoint => hcoefficient point (hsupport hpoint)) (hdrift.mono hsupport)
    (fun point hpoint => hfunction point (hsupport hpoint)) (hsource.mono hsupport)
    ellipticity bound bound bound bound bound bound hellipticity hbound hbound
    (fun point hpoint => hcoercive point (hsupport hpoint))
    (fun point hpoint => hflux point (hsupport hpoint))
    (fun point hpoint => hcoefficientDerivative point (hsupport hpoint))
    (fun point hpoint => hdriftBound point (hsupport hpoint))
    (fun point hpoint => hsourceBound point (hsupport hpoint))
    (fun point hpoint => hvalue point (hsupport hpoint))
    (fun point hpoint => hequation point (hsupport hpoint))
  have hgradientContinuous : ContinuousOn (gradient function) (tsupport outerCutoff) :=
    fun point hpoint => (coordinate_gradient_contDiffAt_one
      (hfunction point (hsupport hpoint))).continuousAt.continuousWithinAt
  have hintegrable : Integrable (fun point => outerCutoff point ^ 2 * ‖gradient function point‖ ^ 2) :=
    integrable_of_tsupport_subset_compact _ (tsupport outerCutoff) outerCutoff.hasCompactSupport
      ((outerCutoff.continuous.pow 2).continuousOn.mul (hgradientContinuous.norm.pow 2)) (by
        intro point hpoint
        by_contra houtside
        exact hpoint (by simp only [image_eq_zero_of_notMem_tsupport houtside,
          zero_pow two_ne_zero, zero_mul]))
  have hone : ∀ point ∈ closedBall (0 : SpatialPoint) (7 / 4), outerCutoff point = 1 := by
    intro point hpoint
    apply outerCutoff.one_of_mem_closedBall
    exact closedBall_subset_closedBall (by norm_num [outerCutoff]) hpoint
  have hlocal : (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤
      ∫ point, outerCutoff point ^ 2 * ‖gradient function point‖ ^ 2 := by
    have hequal : (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) =
        ∫ point in closedBall (0 : SpatialPoint) (7 / 4),
          outerCutoff point ^ 2 * ‖gradient function point‖ ^ 2 := by
      apply setIntegral_congr_fun isClosed_closedBall.measurableSet
      intro point hpoint
      change ‖gradient function point‖ ^ 2 =
        outerCutoff point ^ 2 * ‖gradient function point‖ ^ 2
      rw [hone point hpoint, one_pow, one_mul]
    rw [hequal]
    exact setIntegral_le_integral hintegrable
      (Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact (hlocal.trans henergy).trans (le_max_left _ _)

theorem exists_uniform_hessian_bound (ellipticity bound : ℝ)
    (hellipticity : 0 < ellipticity) (hbound : 0 ≤ bound) :
    ∃ gradientEnergy ≥ (0 : ℝ), ∃ hessianEnergy ≥ (0 : ℝ),
      ∀ (coefficient : TensorField) (drift : SpatialPoint → SpatialPoint)
        (function source : SpatialPoint → ℝ),
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ 1 coefficient point) →
      ContinuousOn drift (closedBall (0 : SpatialPoint) 2) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ContDiffAt ℝ (⊤ : ℕ∞) function point) →
      ContinuousOn source (closedBall (0 : SpatialPoint) 2) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ vector : SpatialPoint,
        ellipticity * ‖vector‖ ^ 2 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        ‖Elliptic.matrixCLM (coefficient point)‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖fderiv ℝ coefficient point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ‖drift point‖ ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2,
        |source point| ≤ bound * ‖gradient function point‖ + bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, |function point| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ row column,
        |coefficient point row column| ≤ bound) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, ∀ row column,
        |coefficient point row column - (1 : CovariantTensor) row column| ≤ 1 / 6) →
      (∀ point ∈ closedBall (0 : SpatialPoint) 2, Elliptic.nondivOperator
        (fun other => Elliptic.matrixCLM (coefficient other)) drift (fun _ => 0)
          function point = source point) →
      (∫ point in closedBall (0 : SpatialPoint) (7 / 4), ‖gradient function point‖ ^ 2) ≤ gradientEnergy ∧
      (∫ point in closedBall (0 : SpatialPoint) (3 / 2), hessianSquare function point) ≤ hessianEnergy := by
  obtain ⟨gradientEnergy, hgradientEnergy, hgradientEstimate⟩ :=
    exists_uniform_initial_gradient_bound ellipticity bound hellipticity hbound
  obtain ⟨cutoffBound, hcutoffBound, hcutoffDerivatives⟩ :=
    middleCutoff.hasCompactSupport.exists_bound_iteratedFDeriv middleCutoff.contDiff 2
  let volumeBound := volume.real (closedBall (0 : SpatialPoint) (7 / 4))
  let sourceEnergy := 2 * bound ^ 2 * gradientEnergy + 2 * bound ^ 2 * volumeBound
  let valueEnergy := bound ^ 2 * volumeBound
  let hessianEnergy := 16 * cutoffBound ^ 2 * sourceEnergy +
    (16 * cutoffBound ^ 2 * bound ^ 2 + 5184 * bound ^ 2 * cutoffBound ^ 2) * gradientEnergy +
    1296 * bound ^ 2 * cutoffBound ^ 2 * valueEnergy
  have hvolumeBound : 0 ≤ volumeBound := ENNReal.toReal_nonneg
  have hsourceEnergy : 0 ≤ sourceEnergy := by dsimp [sourceEnergy]; positivity
  have hvalueEnergy : 0 ≤ valueEnergy := by dsimp [valueEnergy]; positivity
  have hhessianEnergy : 0 ≤ hessianEnergy := by dsimp [hessianEnergy]; positivity
  refine ⟨gradientEnergy, hgradientEnergy, hessianEnergy, hhessianEnergy, ?_⟩
  intro coefficient drift function source hcoefficient hdrift hfunction hsource hcoercive hflux
    hcoefficientDerivative hdriftBound hsourceBound hvalue hentries hclose hequation
  have hgradient := hgradientEstimate coefficient drift function source hcoefficient hdrift
    (fun point hpoint => (hfunction point hpoint).of_le (by simp)) hsource hcoercive hflux
    hcoefficientDerivative hdriftBound hsourceBound hvalue hequation
  refine ⟨hgradient, ?_⟩
  have hsupport : tsupport middleCutoff = closedBall (0 : SpatialPoint) (7 / 4) :=
    middleCutoff.tsupport_eq
  have hsubset : tsupport middleCutoff ⊆ closedBall (0 : SpatialPoint) 2 := by
    rw [hsupport]
    exact closedBall_subset_closedBall (by norm_num)
  have hsourceEstimate := source_square_integral_of_growth function source
    (closedBall (0 : SpatialPoint) (7 / 4)) (isCompact_closedBall _ _)
    (fun point hpoint => (hfunction point (closedBall_subset_closedBall (by norm_num) hpoint)).of_le (by simp))
    (hsource.mono (closedBall_subset_closedBall (by norm_num))) bound bound hbound hbound
    (fun point hpoint => hsourceBound point (closedBall_subset_closedBall (by norm_num) hpoint))
  have hsourceBound' : (∫ point in tsupport middleCutoff, source point ^ 2) ≤ sourceEnergy := by
    rw [hsupport]
    change (∫ point in closedBall (0 : SpatialPoint) (7 / 4), source point ^ 2) ≤
      2 * bound ^ 2 * gradientEnergy +
        2 * bound ^ 2 * volume.real (closedBall (0 : SpatialPoint) (7 / 4))
    exact hsourceEstimate.trans (add_le_add
      (mul_le_mul_of_nonneg_left hgradient (by positivity : 0 ≤ 2 * bound ^ 2)) le_rfl)
  have hvalueEstimate := integral_value_square_of_bound function
    (closedBall (0 : SpatialPoint) (7 / 4)) (isCompact_closedBall _ _)
    (fun point hpoint => (hfunction point (closedBall_subset_closedBall (by norm_num) hpoint)).continuousAt.continuousWithinAt)
    bound hbound (fun point hpoint => hvalue point (closedBall_subset_closedBall (by norm_num) hpoint))
  have hvalueBound' : (∫ point in tsupport middleCutoff, function point ^ 2) ≤ valueEnergy := by
    simpa only [hsupport, valueEnergy, volumeBound] using hvalueEstimate
  have hgradientBound' : (∫ point in tsupport middleCutoff, ‖gradient function point‖ ^ 2) ≤ gradientEnergy := by
    simpa only [hsupport] using hgradient
  have hvalueCutoff (point : SpatialPoint) : |middleCutoff point| ≤ cutoffBound := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hcutoffDerivatives 0 (by norm_num) point
  have hfirstCutoff (point : SpatialPoint) (row : SpatialIndex) :
      |partialD row middleCutoff point| ≤ cutoffBound := by
    have hpartial := norm_partialDerivative_le middleCutoff point row
    have hfirst : ‖fderiv ℝ middleCutoff point‖ ≤ cutoffBound := by
      simpa only [norm_iteratedFDeriv_one] using hcutoffDerivatives 1 (by norm_num) point
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using hpartial.trans hfirst
  have hsecondCutoff (point : SpatialPoint) (row column : SpatialIndex) :
      |partialD row (partialD column middleCutoff) point| ≤ cutoffBound := by
    have hcutoffAt : ContDiffAt ℝ 2 (middleCutoff : SpatialPoint → ℝ) point :=
      middleCutoff.contDiffAt
    have hpartial := norm_secondPartialDerivative_le hcutoffAt row column
    simpa only [← partialD_eq_partialDerivative, Real.norm_eq_abs] using
      hpartial.trans (hcutoffDerivatives 2 le_rfl point)
  have hcoefficientContinuous : ContinuousOn coefficient (closedBall (0 : SpatialPoint) 2) :=
    fun point hpoint => (hcoefficient point hpoint).continuousAt.continuousWithinAt
  have hlocal := local_hessian_energy_bound coefficient drift middleCutoff function source
    middleCutoff.contDiff middleCutoff.hasCompactSupport
    (fun point hpoint => hfunction point (hsubset hpoint))
    (hcoefficientContinuous.mono hsubset)
    (hsource.mono hsubset) (closedBall (0 : SpatialPoint) (3 / 2)) isClosed_closedBall.measurableSet
    (fun point hpoint => middleCutoff.eventuallyEq_one_of_mem_ball
      (closedBall_subset_ball (by norm_num : (3 / 2 : ℝ) < 13 / 8) hpoint))
    bound cutoffBound cutoffBound cutoffBound bound hbound hcutoffBound hcutoffBound hcutoffBound hbound
    (fun point hpoint => hclose point (hsubset hpoint))
    (fun point hpoint => hentries point (hsubset hpoint)) hvalueCutoff hfirstCutoff hsecondCutoff
    (fun point hpoint => hdriftBound point (hsubset hpoint))
    (fun point hpoint => hequation point (hsubset hpoint))
  have htotal := add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left hsourceBound' (by positivity : 0 ≤ 16 * cutoffBound ^ 2))
      (mul_le_mul_of_nonneg_left hgradientBound'
        (by positivity : 0 ≤ 16 * cutoffBound ^ 2 * bound ^ 2 + 5184 * bound ^ 2 * cutoffBound ^ 2)))
    (mul_le_mul_of_nonneg_left hvalueBound' (by positivity : 0 ≤ 1296 * bound ^ 2 * cutoffBound ^ 2))
  exact hlocal.trans htotal

end

end JSPPenrose.CompactFlatHessian
