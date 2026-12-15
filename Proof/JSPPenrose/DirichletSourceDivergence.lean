module
public import JSPPenrose.HalfSpaceWeakQuotient
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import JSPPenrose.FaceCenteredOddFlux
public import JSPPenrose.DirichletForcingApproximation
public import JSPPenrose.CoordinateWeakSourceH1

/-! A piecewise C1 Dirichlet vector source has the odd extension of its upper divergence. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.NonlinearEvans

noncomputable section
set_option maxHeartbeats 1400000

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology NNReal ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open NeumannReflection ManifoldMixedGraph.ArtificialDirichlet

private theorem signed_extension_congr_on_ball
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    (radius sign : ℝ) {first second : SpatialPoint → ℝ}
    (hequal : first =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] second) :
    signedExtension normal sign first =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal sign second := by
  let upper := openUpperHalfBall normal base radius
  let lower := ball base radius ∩ lowerHalfSpace normal
  have hpreimage : reflection normal ⁻¹' upper = lower := by
    ext point
    simp only [upper, lower, openUpperHalfBall, mem_preimage, mem_inter_iff, mem_ball,
      reflection_dist_center normal base hbase, upperHalfSpace, lowerHalfSpace,
      mem_setOf_eq, reflection_apply_normal, neg_pos]
  have hmeasure : MeasurePreserving (reflection normal) (volume.restrict lower) (volume.restrict upper) := by
    have h := (reflection normal).measurePreserving.restrict_preimage
      (s := upper) (isOpen_openUpperHalfBall normal base radius).measurableSet
    rwa [hpreimage] at h
  have hupper : ∀ᵐ point ∂volume.restrict (ball base radius),
      point ∈ upper → first point = second point :=
    ae_restrict_of_ae ((ae_restrict_iff'
      (isOpen_openUpperHalfBall normal base radius).measurableSet).mp hequal)
  have hlower : ∀ᵐ point ∂volume.restrict (ball base radius),
      point ∈ lower → first (reflection normal point) = second (reflection normal point) :=
    ae_restrict_of_ae ((ae_restrict_iff' (isOpen_ball.measurableSet.inter
      (measurableSet_lowerHalfSpace normal))).mp (hmeasure.quasiMeasurePreserving.ae hequal))
  have hnonzero : ∀ᵐ point : SpatialPoint ∂volume, point normal ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using volume_interface normal
  filter_upwards [hupper, hlower, ae_restrict_of_ae hnonzero,
    ae_restrict_mem isOpen_ball.measurableSet] with point hu hl hn hb
  rcases lt_or_gt_of_ne hn with hnegative | hpositive
  · rw [signedExtension_of_neg normal sign first hnegative,
      signedExtension_of_neg normal sign second hnegative, hl ⟨hb, hnegative⟩]
  · rw [signedExtension_of_nonneg normal sign first hpositive.le,
      signedExtension_of_nonneg normal sign second hpositive.le, hu ⟨hb, hpositive⟩]

def upperVectorDivergence (normal : SpatialIndex) (source : SpatialPoint → SpatialPoint)
    (point : SpatialPoint) : ℝ :=
  ∑ row : SpatialIndex, withinPartial normal row (fun other => source other row) point

theorem dirichlet_reflected_source_divergence
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (source : SpatialPoint → SpatialPoint)
    (hsource : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 source (closedUpperHalfSpace normal) point) :
    ∃ divergence : L2D (ball base radius),
      (divergence : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        signedExtension normal (-1) (upperVectorDivergence normal source) ∧
      ∀ test : SpatialPoint → ℝ, IsTestFn (ball base radius) test →
        (∫ point in ball base radius,
          inner ℝ (CompactFlatHessian.dirichletReflectedVector normal source point) (gradient test point)) =
          -(∫ point in ball base radius, divergence point * test point) := by
  let upper := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  have hupper : IsOpen upper := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) normal).continuous)
  have hsubset : upper ⊆ compact := fun p hp => ⟨ball_subset_closedBall hp.1, show 0 ≤ p normal from (show 0 < p normal from hp.2).le⟩
  have hentry (row : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => source other row) (closedUpperHalfSpace normal) point :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.contDiffAt.comp_contDiffWithinAt point (hsource point hp)
  have hentryOn (row : SpatialIndex) : ContDiffOn ℝ 1 (fun point => source point row) upper :=
    fun point hp => (hentry row point (hsubset hp)).mono (fun y ho => show 0 ≤ y normal from (show 0 < y normal from ho.2).le)
  have hentryContinuous (row : SpatialIndex) : ContinuousOn (fun point => source point row) compact :=
    fun point hp => (hentry row point hp).continuousWithinAt.mono inter_subset_right
  have hpartialContinuous (row : SpatialIndex) :
      ContinuousOn (withinPartial normal row (fun other => source other row)) compact := by
    intro point hp
    exact (((hentry row point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hentryMem (row : SpatialIndex) :
      MemLp (fun point => source point row) 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupper.measurableSet hcompact hsubset
      (hentryContinuous row) 2
  have hpartialMem (row : SpatialIndex) :
      MemLp (withinPartial normal row (fun other => source other row)) 2 (volume.restrict upper) :=
    WeakRegularizedSource.memLp_of_continuousOn_compact hupper.measurableSet hcompact hsubset
      (hpartialContinuous row) 2
  have hdivergenceMem : MemLp (upperVectorDivergence normal source) 2 (volume.restrict upper) :=
    memLp_finsetSum Finset.univ (fun row _ => hpartialMem row)
  let components := fun row => (hentryMem row).toLp (fun point => source point row)
  let negativeDivergence := hdivergenceMem.neg.toLp (fun point => -upperVectorDivergence normal source point)
  have hcomponents (row : SpatialIndex) : (components row : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] fun point => source point row := (hentryMem row).coeFn_toLp
  have hnegativeDivergence : (negativeDivergence : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] fun point => -upperVectorDivergence normal source point :=
    hdivergenceMem.neg.coeFn_toLp
  have hparts (row : SpatialIndex) (test : SpatialPoint → ℝ) (htest : IsTestFn upper test) :
      (∫ point in upper, source point row * partialD row test point) =
        -(∫ point in upper, withinPartial normal row (fun other => source other row) point * test point) := by
    have hweak := EllipticPdes.hasWeakFDerivOn_fderiv (Ω := ⟨upper, hupper⟩) (μ := volume) (hentryOn row)
    have hidentity := (hweak (spatialDirection row)).integral_eq
      htest.contDiff htest.hasCompactSupport htest.tsupport_subset
    have hzeroTest (point : SpatialPoint) (hp : point ∉ upper) : test point = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm => hp (htest.tsupport_subset hm))
    have hzeroGradient (point : SpatialPoint) (hp : point ∉ upper) : partialD row test point = 0 := by
      simp only [partialD, fderiv_of_notMem_tsupport ℝ
        (fun hm => hp (htest.tsupport_subset hm)), ContinuousLinearMap.zero_apply]
    have hleft : (∫ point, source point row * partialD row test point) =
        ∫ point in upper, source point row * partialD row test point :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hp => by rw [hzeroGradient point hp, mul_zero])).symm
    have hright : (∫ point, partialD row (fun other => source other row) point * test point) =
        ∫ point in upper, withinPartial normal row (fun other => source other row) point * test point := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun point hp => by rw [hzeroTest point hp, mul_zero])]
      apply setIntegral_congr_fun hupper.measurableSet
      intro point hp
      change partialD row (fun other => source other row) point * test point = _
      simp only [withinPartial_eq_partialDerivative normal row (fun other => source other row) hp.2]
      rfl
    have h : (∫ point, source point row * partialD row test point) =
        -(∫ point, partialD row (fun other => source other row) point * test point) := by
      simpa only [partialD, spatialDirection, smul_eq_mul, mul_comm] using hidentity
    rw [hleft, hright] at h
    exact h
  have hlocal (test : SpatialPoint → ℝ) (htest : IsTestFn upper test) :
      (∑ row, ∫ point in upper, components row point * partialD row test point) =
        ∫ point in upper, negativeDivergence point * test point := by
    have hterm (row : SpatialIndex) : IntegrableOn
        (fun point => withinPartial normal row (fun other => source other row) point * test point)
        upper volume := (hpartialMem row).integrable_mul htest.memLp
    calc
      _ = ∑ row, ∫ point in upper, source point row * partialD row test point := by
        apply Finset.sum_congr rfl
        intro row _
        exact integral_congr_ae ((hcomponents row).mono fun point hp => congrArg (fun a : ℝ => a * partialD row test point) hp)
      _ = -(∑ row, ∫ point in upper,
          withinPartial normal row (fun other => source other row) point * test point) := by
        simpa only [Finset.sum_neg_distrib] using
          (Finset.sum_congr rfl (fun row _ => hparts row test htest))
      _ = ∫ point in upper, -upperVectorDivergence normal source point * test point := by
        simp only [upperVectorDivergence, neg_mul, Finset.sum_mul]
        rw [integral_neg, integral_finsetSum _ (fun row _ => hterm row)]
      _ = _ := integral_congr_ae (hnegativeDivergence.symm.mono fun point hp => congrArg (fun a : ℝ => a * test point) hp)
  have hdivergenceReflected :
      MemLp (signedExtension normal (-1) (upperVectorDivergence normal source)) 2
        (volume.restrict (ball base radius)) :=
    memLp_signedExtension_on_ball normal (-1) radius base hbase hdivergenceMem
  let divergence := hdivergenceReflected.toLp (signedExtension normal (-1) (upperVectorDivergence normal source))
  have hdivergence : (divergence : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
      signedExtension normal (-1) (upperVectorDivergence normal source) := hdivergenceReflected.coeFn_toLp
  have hzeroExtended (value : L2D upper) : (extendL2 hupper.measurableSet value : SpatialPoint → ℝ)
      =ᵐ[volume.restrict upper] value := by
    filter_upwards [ae_restrict_of_ae (coeFn_extendL2 hupper.measurableSet value),
      ae_restrict_mem hupper.measurableSet] with point hp hm
    simpa only [indicator_of_mem hm] using hp
  have hcomponentReflected (row : SpatialIndex) :
      signedExtension normal (-reflectionSign normal row) (extendL2 hupper.measurableSet (components row))
        =ᵐ[volume.restrict (ball base radius)]
          signedExtension normal (-reflectionSign normal row) (fun point => source point row) :=
    signed_extension_congr_on_ball normal base hbase radius _ ((hzeroExtended _).trans (hcomponents row))
  have hnegativeReflected : signedExtension normal (-1) (extendL2 hupper.measurableSet negativeDivergence)
      =ᵐ[volume.restrict (ball base radius)] fun point => -divergence point := by
    have h := signed_extension_congr_on_ball normal base hbase radius (-1)
      ((hzeroExtended _).trans hnegativeDivergence)
    filter_upwards [h, hdivergence] with point hp hd
    rw [hp, hd]
    by_cases hn : 0 ≤ point normal
    · simp only [signedExtension_of_nonneg normal (-1) _ hn]
    · simp only [signedExtension_of_neg normal (-1) _ (lt_of_not_ge hn), neg_mul, mul_neg]
  refine ⟨divergence, hdivergence, ?_⟩
  intro test htest
  have h := odd_flux_identity_of_local_L2_tests_at_face_center normal base hbase radius
    components negativeDivergence hlocal test htest
  have hleft : (∑ row, ∫ point,
      signedExtension normal (-reflectionSign normal row) (extendL2 hupper.measurableSet (components row)) point *
        partialD row test point) =
        ∫ point in ball base radius,
          inner ℝ (CompactFlatHessian.dirichletReflectedVector normal source point) (gradient test point) := by
    have hterm (row : SpatialIndex) : IntegrableOn (fun point =>
        signedExtension normal (-reflectionSign normal row) (extendL2 hupper.measurableSet (components row)) point *
          partialD row test point) (ball base radius) volume :=
      (memLp_signedExtension_on_ball normal _ radius base hbase
        ((Lp.memLp (extendL2 hupper.measurableSet (components row))).mono_measure Measure.restrict_le_self)).integrable_mul
          (htest.memLp_partialD row)
    calc
      _ = ∑ row, ∫ point in ball base radius,
          signedExtension normal (-reflectionSign normal row) (extendL2 hupper.measurableSet (components row)) point *
            partialD row test point := by
        apply Finset.sum_congr rfl
        intro row _
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro point hp
        have hzero : partialD row test point = 0 := by
          simp only [partialD, fderiv_of_notMem_tsupport ℝ
            (fun hm => hp (htest.tsupport_subset hm)), ContinuousLinearMap.zero_apply]
        rw [hzero, mul_zero]
      _ = ∫ point in ball base radius, ∑ row,
          signedExtension normal (-reflectionSign normal row) (extendL2 hupper.measurableSet (components row)) point *
            partialD row test point := (integral_finsetSum _ (fun row _ => hterm row)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hcomponentReflected] with point hp
        simp only [hp, CompactFlatHessian.dirichletReflectedVector, PiLp.inner_apply,
          PiLp.toLp_apply, Real.inner_apply, gradient_coordinate_apply, partialD_eq_partialDerivative]
  have hright : (∫ point, signedExtension normal (-1)
      (extendL2 hupper.measurableSet negativeDivergence) point * test point) =
        -(∫ point in ball base radius, divergence point * test point) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun point hp => by rw [image_eq_zero_of_notMem_tsupport
        (fun hm => hp (htest.tsupport_subset hm)), mul_zero])]
    calc
      _ = ∫ point in ball base radius, -divergence point * test point :=
        integral_congr_ae (hnegativeReflected.mono fun point hp => by rw [hp])
      _ = _ := by simp only [neg_mul, integral_neg]
  exact hleft.symm.trans (h.trans hright)

end

end JSPPenrose.NonlinearEvans
