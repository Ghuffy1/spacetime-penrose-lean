module

public import JSPPenrose.NeumannWeakGradientAtCenter
public import JSPPenrose.CompactCoordinateCover
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
Even reflection of a C1 scalar with zero normal derivative on the flat
boundary. The derivatives from the two closed half-balls agree on their
intersection and give a continuous derivative on the whole ball.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Metric Set
open scoped Topology ContDiff

namespace JSPPenrose.NeumannReflection

def evenReflectedCovector (normal : SpatialIndex)
    (covector : SpatialPoint → SpatialPoint →L[ℝ] ℝ) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] ℝ :=
  if 0 ≤ point normal then covector point
  else (covector (reflection normal point)).comp
    (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap

theorem covector_comp_reflection_of_normal_zero (normal : SpatialIndex)
    (covector : SpatialPoint →L[ℝ] ℝ)
    (hnormal : covector (EuclideanSpace.single normal 1) = 0) :
    covector.comp (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap = covector := by
  ext vector
  have hreflection : reflection normal vector =
      vector - (2 * vector normal) • EuclideanSpace.single normal 1 := by
    ext index
    by_cases hindex : index = normal
    · subst index
      simp [reflection_apply, reflectionSign]
      ring
    · simp [reflection_apply, reflectionSign, hindex]
  change covector (reflection normal vector) = covector vector
  rw [hreflection, map_sub, map_smul, hnormal, smul_zero, sub_zero]

theorem evenReflectedCovector_eq_on_lower (normal : SpatialIndex)
    {base : SpatialPoint} {radius : ℝ} (covector : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hnormal : ∀ point ∈ closedBall base radius, point normal = 0 →
      covector point (EuclideanSpace.single normal 1) = 0)
    {point : SpatialPoint} (hball : point ∈ closedBall base radius) (hlower : point normal ≤ 0) :
    evenReflectedCovector normal covector point =
      (covector (reflection normal point)).comp
        (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap := by
  by_cases hnonnegative : 0 ≤ point normal
  · have hzero : point normal = 0 := le_antisymm hlower hnonnegative
    rw [evenReflectedCovector, ite_eq_left hnonnegative,
      reflection_fix_of_normal_zero normal point hzero]
    exact (covector_comp_reflection_of_normal_zero normal (covector point)
      (hnormal point hball hzero)).symm
  · simp only [evenReflectedCovector, ite_eq_right hnonnegative]

theorem evenReflectedCovector_apply_single (normal index : SpatialIndex)
    (covector : SpatialPoint → SpatialPoint →L[ℝ] ℝ) (point : SpatialPoint) :
    evenReflectedCovector normal covector point (EuclideanSpace.single index 1) =
      gradientExtension normal
        (fun coordinate other => covector other (EuclideanSpace.single coordinate 1)) index point := by
  by_cases hpoint : 0 ≤ point normal
  · simp only [evenReflectedCovector, ite_eq_left hpoint, gradientExtension,
      signedExtension_of_nonneg normal _ _ hpoint]
  · have hreflection : reflection normal (EuclideanSpace.single index (1 : ℝ)) =
        reflectionSign normal index • EuclideanSpace.single index (1 : ℝ) := by
      ext other
      rw [reflection_apply]
      by_cases hequal : other = index
      · subst hequal
        simp
      · simp [hequal]
    simp only [evenReflectedCovector, ite_eq_right hpoint, ContinuousLinearMap.comp_apply,
      gradientExtension, signedExtension_of_neg normal _ _ (lt_of_not_ge hpoint)]
    change covector (reflection normal point) (reflection normal (EuclideanSpace.single index 1)) = _
    rw [hreflection, map_smul, smul_eq_mul]

theorem continuousOn_evenReflectedCovector (normal : SpatialIndex)
    (base : SpatialPoint) (hbase : base normal = 0) (radius : ℝ)
    (covector : SpatialPoint → SpatialPoint →L[ℝ] ℝ)
    (hcontinuous : ContinuousOn covector (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ closedBall base radius, point normal = 0 →
      covector point (EuclideanSpace.single normal 1) = 0) :
    ContinuousOn (evenReflectedCovector normal covector) (closedBall base radius) := by
  let upper := closedBall base radius ∩ {point : SpatialPoint | 0 ≤ point normal}
  let lower := closedBall base radius ∩ {point : SpatialPoint | point normal ≤ 0}
  have hupper : ContinuousOn (evenReflectedCovector normal covector) upper := by
    apply hcontinuous.congr
    intro point hpoint
    exact ite_eq_left hpoint.2
  have hmaps : MapsTo (reflection normal) lower upper := by
    intro point hpoint
    refine ⟨?_, ?_⟩
    · simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hpoint.1
    · change 0 ≤ (reflection normal point) normal
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr hpoint.2
  have hlowerBase : ContinuousOn
      (fun point => (covector (reflection normal point)).comp
        (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap) lower :=
    (hcontinuous.comp (reflection normal).continuous.continuousOn hmaps).clm_comp continuousOn_const
  have hlower : ContinuousOn (evenReflectedCovector normal covector) lower := by
    apply hlowerBase.congr
    intro point hpoint
    exact evenReflectedCovector_eq_on_lower normal covector hnormal hpoint.1 hpoint.2
  have hclosedUpper : IsClosed upper := isClosed_closedBall.inter
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hclosedLower : IsClosed lower := isClosed_closedBall.inter
    (isClosed_le (EuclideanSpace.proj normal).continuous continuous_const)
  have hunion : upper ∪ lower = closedBall base radius := by
    ext point
    simp only [upper, lower, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨hball, _⟩ | ⟨hball, _⟩) <;> exact hball
    · intro hball
      rcases le_total 0 (point normal) with hpositive | hnegative
      · exact Or.inl ⟨hball, hpositive⟩
      · exact Or.inr ⟨hball, hnegative⟩
  rw [← hunion]
  exact hupper.union_of_isClosed hlower hclosedUpper hclosedLower

theorem hasFDerivAt_evenExtension_of_closedHalfBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (function : SpatialPoint → ℝ)
    (hsmooth : ContDiffOn ℝ 1 function (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ closedBall base radius, point normal = 0 →
      fderivWithin ℝ function (closedBall base radius ∩ {other | 0 ≤ other normal}) point
        (EuclideanSpace.single normal 1) = 0)
    {point : SpatialPoint} (hpoint : point ∈ ball base radius) :
    HasFDerivAt (evenExtension normal function)
      (evenReflectedCovector normal
        (fderivWithin ℝ function (closedBall base radius ∩ {other | 0 ≤ other normal})) point) point := by
  let upper := closedBall base radius ∩ {other : SpatialPoint | 0 ≤ other normal}
  let lower := closedBall base radius ∩ {other : SpatialPoint | other normal ≤ 0}
  let covector := fderivWithin ℝ function upper
  let reflected := (reflection normal).toContinuousLinearEquiv.toContinuousLinearMap
  have hreflectMaps : MapsTo (reflection normal) lower upper := by
    intro other hother
    refine ⟨?_, ?_⟩
    · simpa only [mem_closedBall, reflection_dist_center normal base hbase] using hother.1
    · change 0 ≤ (reflection normal other) normal
      rw [reflection_apply_normal]
      exact neg_nonneg.mpr hother.2
  have hevenUpper : EqOn (evenExtension normal function) function upper := by
    intro other hother
    exact signedExtension_of_nonneg normal 1 function hother.2
  have hevenLower : EqOn (evenExtension normal function) (function ∘ reflection normal) lower := by
    intro other hother
    by_cases hnonnegative : 0 ≤ other normal
    · have hzero : other normal = 0 := le_antisymm hother.2 hnonnegative
      rw [Function.comp_apply, reflection_fix_of_normal_zero normal other hzero]
      exact signedExtension_of_nonneg normal 1 function hnonnegative
    · simpa only [evenExtension, Function.comp_apply, one_mul] using
        signedExtension_of_neg normal 1 function (lt_of_not_ge hnonnegative)
  have hunion : upper ∪ lower = closedBall base radius := by
    ext other
    simp only [upper, lower, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨hball, _⟩ | ⟨hball, _⟩) <;> exact hball
    · intro hball
      rcases le_total 0 (other normal) with hpositive | hnegative
      · exact Or.inl ⟨hball, hpositive⟩
      · exact Or.inr ⟨hball, hnegative⟩
  have hderivativeUpper (hupper : 0 ≤ point normal) :
      HasFDerivWithinAt (evenExtension normal function) (covector point) upper point := by
    exact ((hsmooth.differentiableOn one_ne_zero point
      ⟨ball_subset_closedBall hpoint, hupper⟩).hasFDerivWithinAt).congr' hevenUpper
        ⟨ball_subset_closedBall hpoint, hupper⟩
  have hderivativeLower (hlower : point normal ≤ 0) :
      HasFDerivWithinAt (evenExtension normal function)
        ((covector (reflection normal point)).comp reflected) lower point := by
    have hreflectedPoint : reflection normal point ∈ upper :=
      hreflectMaps ⟨ball_subset_closedBall hpoint, hlower⟩
    have hfunction := (hsmooth.differentiableOn one_ne_zero _ hreflectedPoint).hasFDerivWithinAt
    have hcomposition := hfunction.comp point
      (reflection normal).toContinuousLinearEquiv.hasFDerivAt.hasFDerivWithinAt hreflectMaps
    exact hcomposition.congr' hevenLower ⟨ball_subset_closedBall hpoint, hlower⟩
  by_cases hpositive : 0 ≤ point normal
  · have hupper := hderivativeUpper hpositive
    have hlower : HasFDerivWithinAt (evenExtension normal function) (covector point) lower point := by
      by_cases hnegative : point normal ≤ 0
      · have hzero : point normal = 0 := le_antisymm hnegative hpositive
        have h := hderivativeLower hnegative
        have hequal : (covector (reflection normal point)).comp reflected = covector point := by
          rw [reflection_fix_of_normal_zero normal point hzero]
          exact covector_comp_reflection_of_normal_zero normal (covector point)
            (hnormal point (ball_subset_closedBall hpoint) hzero)
        rwa [hequal] at h
      · apply HasFDerivWithinAt.of_notMem_closure
        rw [(isClosed_closedBall.inter
          (isClosed_le (EuclideanSpace.proj normal).continuous continuous_const)).closure_eq]
        exact fun hmem => hnegative hmem.2
    have hclosed := hupper.union hlower
    rw [hunion] at hclosed
    simpa only [evenReflectedCovector, ite_eq_left hpositive] using
      hclosed.hasFDerivAt (closedBall_mem_nhds_of_mem hpoint)
  · have hnegative : point normal ≤ 0 := (lt_of_not_ge hpositive).le
    have hlower := hderivativeLower hnegative
    have hupper : HasFDerivWithinAt (evenExtension normal function)
        ((covector (reflection normal point)).comp reflected) upper point := by
      apply HasFDerivWithinAt.of_notMem_closure
      rw [(isClosed_closedBall.inter
        (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)).closure_eq]
      exact fun hmem => hpositive hmem.2
    have hclosed := hupper.union hlower
    rw [hunion] at hclosed
    simpa only [evenReflectedCovector, ite_eq_right hpositive] using
      hclosed.hasFDerivAt (closedBall_mem_nhds_of_mem hpoint)

theorem contDiffOn_evenExtension_of_neumann
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (hradius : 0 < radius) (function : SpatialPoint → ℝ)
    (hsmooth : ContDiffOn ℝ 1 function (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ closedBall base radius, point normal = 0 →
      fderivWithin ℝ function (closedBall base radius ∩ {other | 0 ≤ other normal}) point
        (EuclideanSpace.single normal 1) = 0) :
    ContDiffOn ℝ 1 (evenExtension normal function) (ball base radius) ∧
      ∀ point ∈ ball base radius,
        fderiv ℝ (evenExtension normal function) point =
          evenReflectedCovector normal
            (fderivWithin ℝ function (closedBall base radius ∩ {other | 0 ≤ other normal})) point := by
  let upper := closedBall base radius ∩ {other : SpatialPoint | 0 ≤ other normal}
  let covector := fderivWithin ℝ function upper
  have hunique : UniqueDiffOn ℝ upper := by
    apply uniqueDiffOn_convex
      ((convex_closedBall base radius).inter
        ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj normal).toLinearMap))
    let point := base + (radius / 2) • EuclideanSpace.single normal 1
    have hpointBall : point ∈ ball base radius := by
      rw [mem_ball, dist_eq_norm]
      simp only [point, add_sub_cancel_left, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, abs_of_pos (half_pos hradius)]
      exact half_lt_self hradius
    have hpointNormal : 0 < point normal := by
      simp only [point, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_eq_left True.intro, mul_one, hbase, zero_add]
      exact half_pos hradius
    refine ⟨point, ?_⟩
    rw [interior_inter]
    exact ⟨mem_interior_iff_mem_nhds.mpr
      (mem_of_superset (isOpen_ball.mem_nhds hpointBall) ball_subset_closedBall),
      mem_interior_iff_mem_nhds.mpr (mem_of_superset
        ((isOpen_lt continuous_const (EuclideanSpace.proj normal).continuous).mem_nhds hpointNormal)
        (fun _ h => h.le))⟩
  have hcontinuous : ContinuousOn (evenReflectedCovector normal covector) (closedBall base radius) :=
    continuousOn_evenReflectedCovector normal base hbase radius covector
      (hsmooth.continuousOn_fderivWithin hunique le_rfl) hnormal
  have hderivative (point : SpatialPoint) (hpoint : point ∈ ball base radius) :
      HasFDerivAt (evenExtension normal function) (evenReflectedCovector normal covector point) point :=
    hasFDerivAt_evenExtension_of_closedHalfBall normal base hbase function hsmooth hnormal hpoint
  have hformula : EqOn (fderiv ℝ (evenExtension normal function))
      (evenReflectedCovector normal covector) (ball base radius) :=
    fun point hpoint => (hderivative point hpoint).fderiv
  refine ⟨?_, hformula⟩
  rw [show (1 : ℕ∞ω) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun point hpoint => (hderivative point hpoint).differentiableAt.differentiableWithinAt,
    by simp, contDiffOn_zero.mpr ?_⟩
  exact (hcontinuous.mono ball_subset_closedBall).congr hformula

theorem fderiv_evenExtension_apply_single_of_neumann
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius : ℝ} (function : SpatialPoint → ℝ)
    (hsmooth : ContDiffOn ℝ 1 function (closedBall base radius ∩ {point | 0 ≤ point normal}))
    (hnormal : ∀ point ∈ closedBall base radius, point normal = 0 →
      fderivWithin ℝ function (closedBall base radius ∩ {other | 0 ≤ other normal}) point
        (EuclideanSpace.single normal 1) = 0)
    {point : SpatialPoint} (hpoint : point ∈ ball base radius) (index : SpatialIndex) :
    fderiv ℝ (evenExtension normal function) point (EuclideanSpace.single index 1) =
      gradientExtension normal
        (fun coordinate other => fderivWithin ℝ function
          (closedBall base radius ∩ {third | 0 ≤ third normal}) other
          (EuclideanSpace.single coordinate 1)) index point := by
  rw [(hasFDerivAt_evenExtension_of_closedHalfBall normal base hbase function hsmooth hnormal hpoint).fderiv]
  exact evenReflectedCovector_apply_single normal index _ point

end JSPPenrose.NeumannReflection
