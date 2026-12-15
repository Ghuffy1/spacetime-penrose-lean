module

public import JSPPenrose.NeumannWeakGradient

/-!
The reflected weak-gradient theorem on balls with arbitrary centers on the
reflection interface. The source is unrestricted outside the closed half-ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal

namespace JSPPenrose.NeumannReflection

variable {dimension : ℕ}

theorem reflection_fix_of_normal_zero (normal : Fin dimension)
    (center : CoordinateSpace dimension) (hcenter : center normal = 0) :
    reflection normal center = center := by
  ext index
  rw [reflection_apply]
  by_cases hindex : index = normal
  · subst hindex
    simp [hcenter]
  · simp [reflectionSign, hindex]

theorem reflection_dist_center (normal : Fin dimension)
    (center : CoordinateSpace dimension) (hcenter : center normal = 0)
    (point : CoordinateSpace dimension) :
    dist (reflection normal point) center = dist point center := by
  calc
    dist (reflection normal point) center =
        dist (reflection normal point) (reflection normal center) := by
      rw [reflection_fix_of_normal_zero normal center hcenter]
    _ = dist point center := (reflection normal).dist_map point center

theorem evenExtension_lipschitzOn_centeredBall (normal : Fin dimension) (radius : ℝ)
    (center : CoordinateSpace dimension) (hcenter : center normal = 0)
    {function : CoordinateSpace dimension → ℝ} {constant : ℝ≥0}
    (hlipschitz : ∀ first ∈ Metric.ball center radius,
      0 ≤ first normal → ∀ second ∈ Metric.ball center radius,
      0 ≤ second normal → |function first - function second| ≤ constant * ‖first - second‖) :
    LipschitzOnWith constant (evenExtension normal function)
      (Metric.ball center radius) := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro first hfirst second hsecond
  have hfoldDist (point : CoordinateSpace dimension) :
      dist (foldUpper normal point) center = dist point center := by
    by_cases hpoint : 0 ≤ point normal
    · simp only [foldUpper, ite_eq_left hpoint]
    · simp only [foldUpper, ite_eq_right hpoint]
      exact reflection_dist_center normal center hcenter point
  have hfirstFold : foldUpper normal first ∈ Metric.ball center radius := by
    simpa only [Metric.mem_ball, hfoldDist] using hfirst
  have hsecondFold : foldUpper normal second ∈ Metric.ball center radius := by
    simpa only [Metric.mem_ball, hfoldDist] using hsecond
  have h := hlipschitz _ hfirstFold (foldUpper_nonneg normal first)
    _ hsecondFold (foldUpper_nonneg normal second)
  simp only [evenExtension_eq_comp_fold, Function.comp_apply, dist_eq_norm, Real.norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left (norm_foldUpper_sub_le normal first second)
    constant.coe_nonneg)

theorem integral_evenExtension_test_on_centeredBall (normal index : Fin dimension) (radius : ℝ)
    (center : CoordinateSpace dimension) (hcenter : center normal = 0)
    {function : CoordinateSpace dimension → ℝ} {constant : ℝ≥0}
    (hfunction : ∀ point ∈ Metric.ball center radius,
      0 < point normal → DifferentiableAt ℝ function point)
    (hlipschitz : ∀ first ∈ Metric.ball center radius,
      0 ≤ first normal → ∀ second ∈ Metric.ball center radius,
      0 ≤ second normal → |function first - function second| ≤ constant * ‖first - second‖)
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htestBall : tsupport test ⊆ Metric.ball center radius) :
    Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume ∧
    Integrable (fun point => evenExtension normal function point * partialDerivative index test point) volume ∧
    (∫ point, gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) =
      -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
  obtain ⟨extension, hextension, hequal⟩ :=
    (evenExtension_lipschitzOn_centeredBall normal radius center hcenter hlipschitz).extend_real
  have hnonzero : ∀ᵐ point : CoordinateSpace dimension ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  have hline (point : CoordinateSpace dimension) (hpoint : point ∈ tsupport test)
      (hnonzero : point normal ≠ 0) :
      lineDeriv ℝ extension point (EuclideanSpace.single index 1) =
        gradientExtension normal (fun coordinate => partialDerivative coordinate function) index point := by
    have hpointBall := htestBall hpoint
    have hgerm : extension =ᶠ[𝓝 point] evenExtension normal function := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hpointBall] with other hother
      exact (hequal hother).symm
    rw [hgerm.lineDeriv_eq]
    rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive
    · have hreflectedBall : reflection normal point ∈
          Metric.ball center radius := by
        simpa only [Metric.mem_ball, reflection_dist_center normal center hcenter] using hpointBall
      have hreflectedPos : 0 < reflection normal point normal := by
        rw [reflection_apply_normal]
        linarith
      have hderivative := hasFDerivAt_evenExtension_of_neg normal
        (hfunction _ hreflectedBall hreflectedPos) hnegative
      rw [hderivative.differentiableAt.lineDeriv_eq_fderiv, hderivative.fderiv]
      have hdirection : reflection normal (EuclideanSpace.single index (1 : ℝ)) =
          reflectionSign normal index • EuclideanSpace.single index (1 : ℝ) := by
        ext other
        rw [reflection_apply]
        by_cases hequal : other = index
        · subst hequal
          simp
        · simp [hequal]
      change fderiv ℝ function (reflection normal point)
        (reflection normal (EuclideanSpace.single index 1)) = _
      rw [hdirection, map_smul]
      simp only [gradientExtension, signedExtension_of_neg normal
        (reflectionSign normal index) (partialDerivative index function) hnegative,
        partialDerivative, smul_eq_mul]
    · have hderivative := hasFDerivAt_evenExtension_of_pos normal
        (hfunction _ hpointBall hpositive) hpositive
      rw [hderivative.differentiableAt.lineDeriv_eq_fderiv, hderivative.fderiv]
      simp only [gradientExtension, signedExtension_of_nonneg normal
        (reflectionSign normal index) (partialDerivative index function) hpositive.le,
        partialDerivative]
  have hleft : (fun point => lineDeriv ℝ extension point
        (EuclideanSpace.single index 1) * test point) =ᵐ[volume]
      fun point => gradientExtension normal
        (fun coordinate => partialDerivative coordinate function) index point * test point := by
    filter_upwards [hnonzero] with point hpointNonzero
    by_cases hpoint : point ∈ tsupport test
    · rw [hline point hpoint hpointNonzero]
    · simp only [image_eq_zero_of_notMem_tsupport hpoint, mul_zero]
  have hright : (fun point => extension point * partialDerivative index test point) =
      fun point => evenExtension normal function point * partialDerivative index test point := by
    funext point
    by_cases hpoint : point ∈ tsupport test
    · rw [← hequal (htestBall hpoint)]
    · have hzero : partialDerivative index test point = 0 := by
        unfold partialDerivative
        rw [fderiv_of_notMem_tsupport ℝ hpoint]
        rfl
      simp only [hzero, mul_zero]
  have hgradientIntegral := (hextension.locallyIntegrable_lineDeriv (μ := volume)
    (EuclideanSpace.single index 1)).integrable_smul_right_of_hasCompactSupport htest.continuous hsupport
  change Integrable (fun point => lineDeriv ℝ extension point
    (EuclideanSpace.single index 1) * test point) volume at hgradientIntegral
  have hpartialContinuous : Continuous (partialDerivative index test) :=
    (htest.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpartialSupport : HasCompactSupport (partialDerivative index test) :=
    hsupport.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single index 1)
  have htestIntegral : Integrable (fun point => extension point * partialDerivative index test point) volume :=
    (hextension.continuous.mul hpartialContinuous).integrable_of_hasCompactSupport hpartialSupport.mul_left
  refine ⟨hgradientIntegral.congr hleft, by rwa [hright] at htestIntegral, ?_⟩
  obtain ⟨testConstant, htestLipschitz⟩ :=
    ContDiff.lipschitzWith_of_hasCompactSupport hsupport htest one_ne_zero
  have htestLine (point : CoordinateSpace dimension) :
      lineDeriv ℝ test point (-EuclideanSpace.single index 1) = -partialDerivative index test point := by
    rw [(htest.differentiable one_ne_zero point).lineDeriv_eq_fderiv]
    simp only [map_neg, partialDerivative]
  calc
    (∫ point, gradientExtension normal
        (fun coordinate => partialDerivative coordinate function) index point * test point) =
        ∫ point, lineDeriv ℝ extension point (EuclideanSpace.single index 1) * test point :=
      integral_congr_ae hleft.symm
    _ = ∫ point, lineDeriv ℝ test point (-EuclideanSpace.single index 1) * extension point :=
      hextension.integral_lineDeriv_mul_eq htestLipschitz hsupport (EuclideanSpace.single index 1)
    _ = -(∫ point, extension point * partialDerivative index test point) := by
      simp_rw [htestLine, neg_mul]
      rw [integral_neg]
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun point => mul_comm _ _
    _ = -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
      rw [hright]

theorem integral_evenExtension_test_of_contDiffOn_centeredHalfBall
    (normal index : Fin dimension) (radius : ℝ)
    (center : CoordinateSpace dimension) (hcenter : center normal = 0)
    {function : CoordinateSpace dimension → ℝ}
    (hfunction : ContDiffOn ℝ 1 function
      (Metric.closedBall center radius ∩
        {point | 0 ≤ point normal}))
    {test : CoordinateSpace dimension → ℝ}
    (htest : ContDiff ℝ 1 test) (hsupport : HasCompactSupport test)
    (htestBall : tsupport test ⊆ Metric.ball center radius) :
    Integrable (fun point => gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) volume ∧
    Integrable (fun point => evenExtension normal function point * partialDerivative index test point) volume ∧
    (∫ point, gradientExtension normal
      (fun coordinate => partialDerivative coordinate function) index point * test point) =
      -(∫ point, evenExtension normal function point * partialDerivative index test point) := by
  have hhalfConvex : Convex ℝ {point : CoordinateSpace dimension | 0 ≤ point normal} :=
    (convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap
  have hhalfClosed : IsClosed {point : CoordinateSpace dimension | 0 ≤ point normal} :=
    isClosed_le continuous_const (EuclideanSpace.proj normal).continuous
  obtain ⟨constant, hlipschitz⟩ := hfunction.exists_lipschitzOnWith one_ne_zero
    ((convex_closedBall center radius).inter hhalfConvex)
    ((isCompact_closedBall center radius).inter_right hhalfClosed)
  apply integral_evenExtension_test_on_centeredBall normal index radius center hcenter
    (constant := constant) _ _ htest hsupport htestBall
  · intro point hpoint hpositive
    have hhalfMem : {other : CoordinateSpace dimension | 0 ≤ other normal} ∈ 𝓝 point := by
      apply Filter.mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpositive)
      exact fun _ otherPositive => otherPositive.le
    have hballMem : Metric.closedBall center radius ∈ 𝓝 point :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hpoint) Metric.ball_subset_closedBall
    exact (hfunction.contDiffAt (Filter.inter_mem hballMem hhalfMem)).differentiableAt one_ne_zero
  · intro first hfirst hfirstNonnegative second hsecond hsecondNonnegative
    simpa only [dist_eq_norm, Real.norm_eq_abs] using
      hlipschitz.dist_le_mul first ⟨Metric.ball_subset_closedBall hfirst, hfirstNonnegative⟩
        second ⟨Metric.ball_subset_closedBall hsecond, hsecondNonnegative⟩


end JSPPenrose.NeumannReflection
