module

public import JSPPenrose.ConstantFluxCancellation
public import JSPPenrose.ArtificialDirichletWeakSolution
public import EllipticPdes.Extension.HalfSpace
public import EllipticPdes.Regularity.CutoffTower

/-! A constant tangential jump across the flat face is divergence-free. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
open JSPPenrose.NonlinearEvans

private theorem halfSpace_integral_tangential_test_zero
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (test : SpatialPoint → ℝ) (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test) :
    (∫ point in upperHalfSpace normal, partialD tangent test point) = 0 := by
  obtain ⟨cutoff, hcutoff, hone, _⟩ :=
    exists_isTestFn_one_nhdsSet_of_isCompact hcompact isOpen_univ (subset_univ _)
  have hvalueAE : (hcutoff.testGraph 0 : SpatialPoint → ℝ) =ᵐ[volume] cutoff := by
    simpa only [IsTestFn.testGraph_zero, Measure.restrict_univ] using hcutoff.coeFn_testCls
  have hpartialAE (index : SpatialIndex) : (hcutoff.testGraph index.succ : SpatialPoint → ℝ)
      =ᵐ[volume] partialD index cutoff := by
    simpa only [IsTestFn.testGraph_succ, Measure.restrict_univ] using hcutoff.coeFn_partialCls index
  have hweak : HasWeakGradOn (upperHalfSpace normal) cutoff (fun index => partialD index cutoff) := by
    have h := EllipticPdes.Extension.hasWeakGradOn_of_mem_W12 (testGraph_mem_W12 hcutoff)
    exact (h.mono (subset_univ _)).congr_ae (ae_restrict_of_ae hvalueAE)
      (fun index => ae_restrict_of_ae (hpartialAE index))
  have hcutoffIntegrable : Integrable cutoff volume := hcutoff.1.continuous.integrable_of_hasCompactSupport hcutoff.2.1
  have hpartialIntegrable : Integrable (partialD tangent cutoff) volume :=
    (hcutoff.1.continuous_partialD (by simp) tangent).integrable_of_hasCompactSupport (hcutoff.2.1.partialD tangent)
  have hidentity := EllipticPdes.Extension.integral_partialD_of_ne (j := normal) htangent
    hcutoffIntegrable.integrableOn hpartialIntegrable.integrableOn hweak htest hcompact
  change (∫ point in upperHalfSpace normal, cutoff point * partialD tangent test point) =
    -(∫ point in upperHalfSpace normal, partialD tangent cutoff point * test point) at hidentity
  have hleft : (∫ point in upperHalfSpace normal, cutoff point * partialD tangent test point) =
      ∫ point in upperHalfSpace normal, partialD tangent test point := by
    apply setIntegral_congr_fun (measurableSet_upperHalfSpace normal)
    intro point _
    dsimp only
    by_cases hpoint : point ∈ tsupport test
    · rw [hone.self_of_nhdsSet point hpoint, one_mul]
    · have hzero : partialD tangent test point = 0 := by
        simp only [partialD, fderiv_of_notMem_tsupport ℝ hpoint, ContinuousLinearMap.zero_apply]
      rw [hzero, mul_zero]
  have hright : (∫ point in upperHalfSpace normal, partialD tangent cutoff point * test point) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro point _
    by_cases hpoint : point ∈ tsupport test
    · have hgerm : cutoff =ᶠ[𝓝 point] fun _ => (1 : ℝ) := nhds_le_nhdsSet hpoint hone
      have hzero : partialD tangent cutoff point = 0 := by
        rw [partialD, hgerm.fderiv_eq]
        simp
      rw [hzero, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport hpoint, mul_zero]
  rw [hleft, hright, neg_zero] at hidentity
  exact hidentity

theorem integral_tangential_jump_test_eq_zero
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (jump : ℝ) (test : SpatialPoint → ℝ)
    (htest : ContDiff ℝ ∞ test) (hcompact : HasCompactSupport test) :
    (∫ point, signedExtension normal (-1) (fun _ => jump) point * partialD tangent test point) = 0 := by
  have hpartial : Integrable (partialD tangent test) volume :=
    (htest.continuous_partialD (by simp) tangent).integrable_of_hasCompactSupport (hcompact.partialD tangent)
  have hmeasurable : Measurable (signedExtension normal (-1) (fun _ : SpatialPoint => jump)) := by
    unfold signedExtension
    exact Measurable.ite
      (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
      measurable_const measurable_const
  have hbound : ∀ point : SpatialPoint, ‖signedExtension normal (-1) (fun _ => jump) point‖ ≤ |jump| := by
    intro point
    by_cases hnormal : 0 ≤ point normal
    · simp only [signedExtension_of_nonneg normal (-1) _ hnormal, Real.norm_eq_abs, le_refl]
    · simp only [signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal),
        neg_one_mul, Real.norm_eq_abs, abs_neg, le_refl]
  have hintegrable : Integrable
      (fun point => signedExtension normal (-1) (fun _ => jump) point * partialD tangent test point) volume :=
    hpartial.bdd_mul hmeasurable.aestronglyMeasurable (Eventually.of_forall hbound)
  have hsplit := integral_split_interface normal hintegrable.integrableOn hintegrable.integrableOn
  have hupper : (∫ point in upperHalfSpace normal,
      signedExtension normal (-1) (fun _ => jump) point * partialD tangent test point) = 0 := by
    calc
      _ = ∫ point in upperHalfSpace normal, jump * partialD tangent test point :=
        setIntegral_congr_fun (measurableSet_upperHalfSpace normal) (fun point hpoint => by
          rw [signedExtension_of_nonneg normal (-1) _ (show 0 ≤ point normal from hpoint.le)])
      _ = jump * ∫ point in upperHalfSpace normal, partialD tangent test point := integral_const_mul _ _
      _ = 0 := by rw [halfSpace_integral_tangential_test_zero normal tangent htangent test htest hcompact, mul_zero]
  have hlower : (∫ point in lowerHalfSpace normal,
      signedExtension normal (-1) (fun _ => jump) point * partialD tangent test point) = 0 := by
    rw [integral_lower_reflected normal]
    have htangentSign : reflectionSign normal tangent = 1 := by simp only [reflectionSign, if_neg htangent]
    have hreflectionSmooth : ContDiff ℝ ∞ (test ∘ reflection normal) :=
      htest.comp (reflection normal).toContinuousLinearEquiv.contDiff
    have hreflectionCompact : HasCompactSupport (test ∘ reflection normal) :=
      hcompact.comp_homeomorph (reflection normal).toHomeomorph
    calc
      _ = ∫ point in upperHalfSpace normal, -jump * partialD tangent (test ∘ reflection normal) point := by
        apply setIntegral_congr_fun (measurableSet_upperHalfSpace normal)
        intro point hpoint
        have hreflected : (reflection normal point) normal < 0 := by
          rw [reflection_apply_normal]
          change 0 < point normal at hpoint
          linarith
        dsimp only
        rw [signedExtension_of_neg normal (-1) _ hreflected]
        have hchain := partialDerivative_comp_reflection (htest.differentiable (by simp)) normal tangent point
        have hequal : partialD tangent (test ∘ reflection normal) point =
            partialD tangent test (reflection normal point) := by
          simpa only [partialD, partialDerivative, spatialDirection, htangentSign, one_mul] using! hchain
        rw [hequal, neg_one_mul]
      _ = -jump * ∫ point in upperHalfSpace normal, partialD tangent (test ∘ reflection normal) point :=
        integral_const_mul _ _
      _ = 0 := by
        rw [halfSpace_integral_tangential_test_zero normal tangent htangent
          (test ∘ reflection normal) hreflectionSmooth hreflectionCompact, mul_zero]
  rw [hupper, hlower, add_zero] at hsplit
  exact hsplit

theorem exists_tangential_jump_reference
    (normal tangent : SpatialIndex) (htangent : tangent ≠ normal)
    (center : SpatialPoint) (radius jump : ℝ) :
    ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball center radius)),
      (reference =ᵐ[volume.restrict (ball center radius)] fun point =>
        signedExtension normal (-1) (fun _ => jump) point • EuclideanSpace.single tangent (1 : ℝ)) ∧
      ∀ test : H01 (ball center radius),
        inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
  let region := ball center radius
  let signed := signedExtension normal (-1) (fun _ : SpatialPoint => jump)
  letI : IsFiniteMeasure (volume.restrict region) := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hmeasurable : Measurable signed := by
    exact Measurable.ite
      (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
      measurable_const measurable_const
  have hbound (point : SpatialPoint) : ‖signed point‖ ≤ ‖jump‖ := by
    by_cases hnormal : 0 ≤ point normal
    · simp only [signed, signedExtension_of_nonneg normal (-1) _ hnormal, le_refl]
    · simp only [signed, signedExtension_of_neg normal (-1) _ (lt_of_not_ge hnormal),
        neg_one_mul, norm_neg, le_refl]
  have hsigned : MemLp signed 2 (volume.restrict region) :=
    (memLp_const jump).of_le hmeasurable.aestronglyMeasurable (Eventually.of_forall hbound)
  let signedClass := hsigned.toLp signed
  let components : SpatialIndex → L2D region := fun index => if index = tangent then signedClass else 0
  let reference := vectorOfClasses components
  have hreference : reference =ᵐ[volume.restrict region] fun point =>
      signed point • EuclideanSpace.single tangent (1 : ℝ) := by
    filter_upwards [vectorOfClasses_ae components, hsigned.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hvector hsignedPoint hzero
    rw [hvector]
    ext index
    by_cases hindex : index = tangent
    · subst index
      simp only [components, if_pos rfl, PiLp.toLp_apply, PiLp.smul_apply,
        EuclideanSpace.single, PiLp.single_apply, if_pos rfl, smul_eq_mul, mul_one, if_true]
      exact hsignedPoint
    · simp only [components, if_neg hindex, PiLp.toLp_apply, hzero, Pi.zero_apply,
        PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, if_neg hindex, smul_eq_mul, mul_zero]
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, (0 : L2D region) point * test point := by
    have hsum : (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, signedClass point * partialD tangent test point := by
      rw [Finset.sum_eq_single tangent]
      · simp only [components, if_pos rfl]
      · intro index _ hindex
        simp only [components, if_neg hindex]
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hzero
        rw [hzero, Pi.zero_apply, zero_mul]
      · simp
    rw [hsum]
    calc
      _ = ∫ point in region, signed point * partialD tangent test point :=
        integral_congr_ae (hsigned.coeFn_toLp.mono fun point hpoint => by rw [hpoint])
      _ = ∫ point, signed point * partialD tangent test point := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hpoint
        have hnot : point ∉ tsupport test := fun hmem => hpoint (htest.2.2 hmem)
        simp only [partialD, fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.zero_apply, mul_zero]
      _ = 0 := integral_tangential_jump_test_eq_zero normal tangent htangent jump test htest.1 htest.2.1
      _ = _ := by
        symm
        apply integral_eq_zero_of_ae
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hzero
        rw [hzero, Pi.zero_apply, zero_mul]
  refine ⟨reference, hreference, ?_⟩
  intro test
  rw [show reference = vectorOfClasses components from rfl, vectorOfClasses_inner]
  have h := flux_identity_on_H01_of_tests components (0 : L2D region) htests test.property
  simpa only [inner_zero_left] using h

end

end JSPPenrose.CompactFlatHessian
