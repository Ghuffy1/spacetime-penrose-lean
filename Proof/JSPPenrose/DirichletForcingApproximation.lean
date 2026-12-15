module

public import JSPPenrose.TangentialJumpCancellation
public import JSPPenrose.ProfileDirichletReflection
public import JSPPenrose.NeumannWeakGradientAtCenter

/-! Reflected upper Holder forcing has divergence-free frozen references. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompactFlatHessian

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.NonlinearEvans

def dirichletReflectedVector (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun index => signedExtension normal (-reflectionSign normal index)
    (fun other => field other index) point)

private theorem dirichletReflectedVector_upper
    (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (hpoint : 0 ≤ point normal) :
    dirichletReflectedVector normal field point = field point := by
  ext index
  simp only [dirichletReflectedVector, PiLp.toLp_apply, signedExtension_of_nonneg normal _ _ hpoint]

private theorem dirichletReflectedVector_lower
    (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) (hpoint : point normal < 0) :
    dirichletReflectedVector normal field point = -reflection normal (field (reflection normal point)) := by
  ext index
  simp only [dirichletReflectedVector, PiLp.toLp_apply, signedExtension_of_neg normal _ _ hpoint,
    PiLp.neg_apply, reflection_apply, neg_mul]

theorem dirichletReflectedVector_norm_difference
    (normal : SpatialIndex) (field firstField : SpatialPoint → SpatialPoint) (point : SpatialPoint) :
    ‖dirichletReflectedVector normal field point - dirichletReflectedVector normal firstField point‖ =
      ‖field (foldUpper normal point) - firstField (foldUpper normal point)‖ := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [dirichletReflectedVector_upper normal _ _ hpoint, foldUpper, if_pos hpoint]
  · simp only [dirichletReflectedVector_lower normal _ _ (lt_of_not_ge hpoint),
      foldUpper, if_neg hpoint, neg_sub_neg, ← map_sub, (reflection normal).norm_map, norm_sub_rev]

theorem exists_dirichlet_constant_reference
    (normal : SpatialIndex) (center : SpatialPoint) (radius : ℝ) (value : SpatialPoint) :
    ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball center radius)),
      (reference =ᵐ[volume.restrict (ball center radius)]
        dirichletReflectedVector normal (fun _ => value)) ∧
      ∀ test : H01 (ball center radius),
        inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0 := by
  classical
  let region : Set SpatialPoint := ball center radius
  letI : IsFiniteMeasure (volume.restrict region) := by
    change IsFiniteMeasure (volume.restrict (ball center radius))
    exact isFiniteMeasure_restrict.mpr (show volume (ball center radius) ≠ ⊤ from measure_ball_ne_top)
  let field := dirichletReflectedVector normal (fun _ => value)
  have hfield (index : SpatialIndex) (point : SpatialPoint) : field point index =
      signedExtension normal (-reflectionSign normal index) (fun _ => value index) point := rfl
  have hmeasurable (index : SpatialIndex) : Measurable (fun point => field point index) := by
    change Measurable (signedExtension normal (-reflectionSign normal index) (fun _ => value index))
    unfold signedExtension
    exact Measurable.ite
      (measurableSet_le measurable_const (EuclideanSpace.proj normal).continuous.measurable)
      measurable_const measurable_const
  have hbound (index : SpatialIndex) (point : SpatialPoint) : ‖field point index‖ ≤ ‖value index‖ := by
    rw [hfield]
    by_cases hpoint : 0 ≤ point normal
    · simp only [signedExtension_of_nonneg normal _ _ hpoint, le_refl]
    · simp only [signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint), Real.norm_eq_abs,
        abs_mul, abs_neg, abs_reflectionSign, one_mul, le_refl]
  have hmem (index : SpatialIndex) : MemLp (fun point => field point index) 2 (volume.restrict region) :=
    (memLp_const (value index)).of_le (hmeasurable index).aestronglyMeasurable
      (Eventually.of_forall (hbound index))
  let components := fun index => (hmem index).toLp (fun point => field point index)
  let reference := vectorOfClasses components
  have hcomponents (index : SpatialIndex) : (components index : SpatialPoint → ℝ)
      =ᵐ[volume.restrict region] fun point => field point index := (hmem index).coeFn_toLp
  have hreference : reference =ᵐ[volume.restrict region] field := by
    filter_upwards [vectorOfClasses_ae components, ae_all_iff.mpr hcomponents] with point hvector hpoint
    rw [hvector]
    ext index
    exact hpoint index
  have htests (test : SpatialPoint → ℝ) (htest : IsTestFn region test) :
      (∑ index, ∫ point in region, components index point * partialD index test point) =
        ∫ point in region, (0 : L2D region) point * test point := by
    have hterm (index : SpatialIndex) :
        (∫ point in region, components index point * partialD index test point) = 0 := by
      calc
        _ = ∫ point in region, field point index * partialD index test point :=
          integral_congr_ae ((hcomponents index).mono fun point hpoint => by rw [hpoint])
        _ = ∫ point, field point index * partialD index test point := by
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro point hpoint
          have hnot : point ∉ tsupport test := fun hmem => hpoint (htest.2.2 hmem)
          simp only [partialD, fderiv_of_notMem_tsupport ℝ hnot, ContinuousLinearMap.zero_apply, mul_zero]
        _ = 0 := by
          by_cases hindex : index = normal
          · subst index
            have hfieldNormal (point : SpatialPoint) : field point normal = value normal := by
              simp [hfield, reflectionSign, signedExtension]
            simp only [hfieldNormal, integral_const_mul]
            have hzero := integral_partial_test_eq_zero
              (⟨univ, isOpen_univ⟩ : Opens SpatialPoint) test ⟨htest.1, htest.2.1, subset_univ _⟩ normal
            have hzeroWhole : (∫ point, partialD normal test point) = 0 := by
              change (∫ point in (univ : Set SpatialPoint), partialD normal test point) = 0 at hzero
              simpa only [setIntegral_univ] using hzero
            rw [hzeroWhole, mul_zero]
          · have hsign : reflectionSign normal index = 1 := by simp only [reflectionSign, if_neg hindex]
            simpa only [hfield, hsign] using
              integral_tangential_jump_test_eq_zero normal index hindex (value index) test htest.1 htest.2.1
    rw [Finset.sum_eq_zero (fun index _ => hterm index)]
    symm
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict region)] with point hzero
    rw [hzero, Pi.zero_apply, zero_mul]
  refine ⟨reference, hreference, ?_⟩
  intro test
  rw [show reference = vectorOfClasses components from rfl, vectorOfClasses_inner]
  have h := JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet.flux_identity_on_H01_of_tests
    components (0 : L2D region) htests test.property
  simpa only [inner_zero_left] using h

theorem reflected_holder_forcing_has_divergence_free_approximation
    (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (constant exponent : ℝ) (hconstant : 0 ≤ constant) (hexponent : 0 ≤ exponent)
    (hholder : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      ‖field first - field second‖ ≤ constant * dist first second ^ exponent)
    (center : SpatialPoint) (radius : ℝ) (hradius : 0 < radius) :
    ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball center radius)),
      (∀ test : H01 (ball center radius),
        inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
      ∀ᵐ point ∂volume.restrict (ball center radius),
        ‖dirichletReflectedVector normal field point - reference point‖ ≤ constant * radius ^ exponent := by
  obtain ⟨reference, hreference, hweak⟩ :=
    exists_dirichlet_constant_reference normal center radius (field (foldUpper normal center))
  refine ⟨reference, hweak, ?_⟩
  filter_upwards [hreference, ae_restrict_mem isOpen_ball.measurableSet] with point hpoint hinside
  rw [hpoint, dirichletReflectedVector_norm_difference]
  have hfold := norm_foldUpper_sub_le normal point center
  have hdistance : dist (foldUpper normal point) (foldUpper normal center) ≤ radius := by
    rw [dist_eq_norm]
    exact hfold.trans (by simpa only [dist_eq_norm] using hinside.le)
  exact (hholder _ (foldUpper_nonneg normal point) _ (foldUpper_nonneg normal center)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdistance hexponent) hconstant)

theorem reflected_holder_forcing_has_domain_reference
    (normal : SpatialIndex) (field : SpatialPoint → SpatialPoint)
    (constant exponent : ℝ) (hconstant : 0 ≤ constant) (hexponent : 0 ≤ exponent)
    (hholder : ∀ first, 0 ≤ first normal → ∀ second, 0 ≤ second normal →
      ‖field first - field second‖ ≤ constant * dist first second ^ exponent)
    (domainCenter : SpatialPoint) (domainRadius : ℝ) (center : SpatialPoint) (radius : ℝ) :
    ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball domainCenter domainRadius)),
      (∀ test : H01 (ball domainCenter domainRadius),
        inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
      ∀ᵐ point ∂volume.restrict (ball domainCenter domainRadius), point ∈ ball center radius →
        ‖dirichletReflectedVector normal field point - reference point‖ ≤ constant * radius ^ exponent := by
  obtain ⟨reference, hreference, hweak⟩ :=
    exists_dirichlet_constant_reference normal domainCenter domainRadius (field (foldUpper normal center))
  refine ⟨reference, hweak, ?_⟩
  filter_upwards [hreference] with point hpoint
  intro hinside
  rw [hpoint, dirichletReflectedVector_norm_difference]
  have hdistance : dist (foldUpper normal point) (foldUpper normal center) ≤ radius :=
    (show dist (foldUpper normal point) (foldUpper normal center) ≤ dist point center by
      simpa only [dist_eq_norm] using norm_foldUpper_sub_le normal point center).trans (mem_ball.mp hinside).le
  exact (hholder _ (foldUpper_nonneg normal point) _ (foldUpper_nonneg normal center)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdistance hexponent) hconstant)

theorem reflected_local_holder_forcing_has_domain_reference
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (outerRadius : ℝ)
    (field : SpatialPoint → SpatialPoint)
    (constant exponent : ℝ) (hconstant : 0 ≤ constant) (hexponent : 0 ≤ exponent)
    (hholder : ∀ first ∈ ball base outerRadius, 0 ≤ first normal →
      ∀ second ∈ ball base outerRadius, 0 ≤ second normal →
        ‖field first - field second‖ ≤ constant * dist first second ^ exponent)
    (forcing : Lp SpatialPoint 2 (volume.restrict (ball base outerRadius)))
    (hforcing : forcing =ᵐ[volume.restrict (ball base outerRadius)] dirichletReflectedVector normal field)
    (center : SpatialPoint) (hcenter : center ∈ ball base outerRadius) (radius : ℝ) :
    ∃ reference : Lp SpatialPoint 2 (volume.restrict (ball base outerRadius)),
      (∀ test : H01 (ball base outerRadius),
        inner ℝ reference (vectorOfClasses (fun index => (test : H1amb _) index.succ)) = 0) ∧
      ∀ᵐ point ∂volume.restrict (ball base outerRadius), point ∈ ball center radius →
        ‖forcing point - reference point‖ ≤ constant * radius ^ exponent := by
  have hfoldBall (point : SpatialPoint) (hpoint : point ∈ ball base outerRadius) :
      foldUpper normal point ∈ ball base outerRadius := by
    by_cases hnormal : 0 ≤ point normal
    · simpa only [foldUpper, if_pos hnormal] using hpoint
    · simpa only [foldUpper, if_neg hnormal, mem_ball,
        reflection_dist_center normal base hbase] using hpoint
  obtain ⟨reference, hreference, hweak⟩ :=
    exists_dirichlet_constant_reference normal base outerRadius (field (foldUpper normal center))
  refine ⟨reference, hweak, ?_⟩
  filter_upwards [hforcing, hreference, ae_restrict_mem isOpen_ball.measurableSet]
    with point hforce hpoint hdomain
  intro hinside
  rw [hforce, hpoint, dirichletReflectedVector_norm_difference]
  have hdistance : dist (foldUpper normal point) (foldUpper normal center) ≤ radius :=
    (show dist (foldUpper normal point) (foldUpper normal center) ≤ dist point center by
      simpa only [dist_eq_norm] using norm_foldUpper_sub_le normal point center).trans (mem_ball.mp hinside).le
  exact (hholder _ (hfoldBall point hdomain) (foldUpper_nonneg normal point)
    _ (hfoldBall center hcenter) (foldUpper_nonneg normal center)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdistance hexponent) hconstant)

end

end JSPPenrose.CompactFlatHessian
