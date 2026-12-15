module

public import JSPPenrose.WeakQuadraticSourceH2
public import JSPPenrose.ScalarHalfBallFirstJetBound
public import JSPPenrose.HalfSpaceWeakQuotient
public import JSPPenrose.BoundarySourceH1Bridge

/-!
The actual regularized source has two weak derivatives on an open upper
half-ball when the scalar is C1 from the upper side and has genuine upper
H3 data. The Hessian L6 input is derived by weak H1 reflection followed by
the full-ball Sobolev estimate. Coefficients require C2 only from the upper
side. The regularization scale is fixed and nonzero.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.NeumannReflection

open EllipticPdes.Sobolev EllipticPdes.Embedding

/-- A genuine weak H1 function on an upper half-ball is L6 on a smaller
upper half-ball, with the constant chosen before the function. -/
theorem exists_eLpNorm_six_le_halfBall
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius) :
    ∃ constant : ℝ≥0, ∀ (function : SpatialPoint → ℝ)
      (derivative : SpatialIndex → SpatialPoint → ℝ),
      MemLp function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) →
      (∀ index, MemLp (derivative index) 2
        (volume.restrict (openUpperHalfBall normal base outerRadius))) →
      HasWeakGradOn (openUpperHalfBall normal base outerRadius) function derivative →
      MemLp function 6 (volume.restrict (openUpperHalfBall normal base radius)) ∧
      eLpNorm function 6 (volume.restrict (openUpperHalfBall normal base radius)) ≤
        constant * (eLpNorm function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) +
          ∑ index, eLpNorm (derivative index) 2
            (volume.restrict (openUpperHalfBall normal base outerRadius))) := by
  let middle := (radius + outerRadius) / 2
  have hmiddle : 0 < middle := by dsimp only [middle]; linarith
  have hradiusMiddle : radius < middle := by dsimp only [middle]; linarith
  have hmiddleOuter : middle < outerRadius := by dsimp only [middle]; linarith
  obtain ⟨sobolevConstant, hsobolev⟩ := exists_eLpNorm_six_le base hradius hradiusMiddle
  refine ⟨2 * sobolevConstant, ?_⟩
  intro function derivative hfunction hderivative hweak
  have hsubset : openUpperHalfBall normal base middle ⊆
      openUpperHalfBall normal base outerRadius := by
    intro point hpoint
    exact ⟨ball_subset_ball hmiddleOuter.le hpoint.1, hpoint.2⟩
  have hextend (value : SpatialPoint → ℝ)
      (hvalue : MemLp value 2 (volume.restrict (openUpperHalfBall normal base outerRadius)))
      (sign : ℝ) (hsign : |sign| = 1) :
      MemLp (signedExtension normal sign value) 2 (volume.restrict (ball base middle)) ∧
      eLpNorm (signedExtension normal sign value) 2 (volume.restrict (ball base middle)) ≤
        2 * eLpNorm value 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) := by
    obtain ⟨hmem, hnorm⟩ := memLp_signedExtension_eLpNorm_le_on_ball normal sign middle hsign base hbase
      2 (by norm_num) (hvalue.mono_measure (Measure.restrict_mono_set volume hsubset))
    refine ⟨hmem, hnorm.trans ?_⟩
    exact mul_le_mul_right (eLpNorm_mono_measure value
      (Measure.restrict_mono_set volume hsubset)) 2
  have hextendFunction := hextend function hfunction 1 (by norm_num)
  have hextendDerivative (index : SpatialIndex) := hextend (derivative index)
    (hderivative index) (reflectionSign normal index) (abs_reflectionSign normal index)
  have hweakExtended := hasWeakGradOn_evenExtension_on_innerBall normal base hbase
    outerRadius middle hmiddle hmiddleOuter hfunction hderivative hweak
  obtain ⟨hsix, hsixBound⟩ := hsobolev (evenExtension normal function)
    (gradientExtension normal derivative) hextendFunction.1
    (fun index => (hextendDerivative index).1) hweakExtended
  have hsum :
      eLpNorm (evenExtension normal function) 2 (volume.restrict (ball base middle)) +
        ∑ index, eLpNorm (gradientExtension normal derivative index) 2
          (volume.restrict (ball base middle)) ≤
      2 * (eLpNorm function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) +
        ∑ index, eLpNorm (derivative index) 2
          (volume.restrict (openUpperHalfBall normal base outerRadius))) := by
    calc
      _ ≤ 2 * eLpNorm function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) +
          ∑ index, 2 * eLpNorm (derivative index) 2
            (volume.restrict (openUpperHalfBall normal base outerRadius)) :=
        add_le_add hextendFunction.2 (Finset.sum_le_sum fun index _ => (hextendDerivative index).2)
      _ = _ := by rw [mul_add, Finset.mul_sum]
  have hfullBound : eLpNorm (evenExtension normal function) 6
      (volume.restrict (ball base radius)) ≤
      ((2 * sobolevConstant : ℝ≥0) : ℝ≥0∞) *
        (eLpNorm function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) +
          ∑ index, eLpNorm (derivative index) 2
            (volume.restrict (openUpperHalfBall normal base outerRadius))) := by
    calc
      _ ≤ (sobolevConstant : ℝ≥0∞) *
          (2 * (eLpNorm function 2 (volume.restrict (openUpperHalfBall normal base outerRadius)) +
            ∑ index, eLpNorm (derivative index) 2
              (volume.restrict (openUpperHalfBall normal base outerRadius)))) :=
        hsixBound.trans (mul_le_mul_right hsum _)
      _ = _ := by push_cast; ring
  have hsubsetFull : openUpperHalfBall normal base radius ⊆ ball base radius := inter_subset_left
  have hequal : evenExtension normal function =ᵐ[volume.restrict (openUpperHalfBall normal base radius)]
      function := by
    apply ae_restrict_of_forall_mem (isOpen_openUpperHalfBall normal base radius).measurableSet
    intro point hpoint
    have hpositive : 0 < point normal := hpoint.2
    exact signedExtension_of_nonneg normal 1 function hpositive.le
  refine ⟨(hsix.mono_measure (Measure.restrict_mono_set volume hsubsetFull)).ae_eq hequal, ?_⟩
  rw [← eLpNorm_congr_ae hequal]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hsubsetFull)).trans hfullBound

theorem gradientWithin_coordinate_apply
    (normal : SpatialIndex) (function : SpatialPoint → ℝ) (point : SpatialPoint)
    (index : SpatialIndex) :
    gradientWithin function (closedUpperHalfSpace normal) point index =
      withinPartial normal index function point := by
  rw [withinPartial, ← inner_gradientWithin_left]
  simpa only [EuclideanSpace.basisFun_apply] using
    (EuclideanSpace.inner_basisFun_real SpatialIndex
      (gradientWithin function (closedUpperHalfSpace normal) point) index).symm

theorem gradCLM_withinPartial
    (normal : SpatialIndex) (function : SpatialPoint → ℝ) (point : SpatialPoint) :
    gradCLM (fun index => withinPartial normal index function) point =
      fderivWithin ℝ function (closedUpperHalfSpace normal) point := by
  rw [gradCLM_eq_toDual]
  have hvector : (WithLp.toLp 2 (fun index => withinPartial normal index function point) : SpatialPoint) =
      gradientWithin function (closedUpperHalfSpace normal) point := by
    ext index
    exact (gradientWithin_coordinate_apply normal function point index).symm
  rw [hvector, toDual_gradientWithin]

end JSPPenrose.NeumannReflection

namespace JSPPenrose.WeakRegularizedSource

open NeumannReflection EllipticPdes.Sobolev EllipticPdes.Embedding

/-- Fixed one-sided C2 coefficients provide H2 data on the open upper side. -/
theorem exists_scalarH2Data_of_contDiffWithinAt_two_halfBall
    (normal : SpatialIndex) (base : SpatialPoint) (radius : ℝ)
    (function : SpatialPoint → ℝ)
    (hsmooth : ∀ point ∈ closedBall base radius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 function (closedUpperHalfSpace normal) point) :
    Nonempty (ScalarH2Data (openUpperHalfBall normal base radius)
      (isOpen_openUpperHalfBall normal base radius) function) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base radius ∩ closedUpperHalfSpace normal
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hunique := uniqueDiffOn_closedUpperHalfSpace normal
  have hfunctionContinuous : ContinuousOn function compact := fun point hpoint =>
    ((hsmooth point hpoint).continuousWithinAt).mono inter_subset_right
  have hfunctionOn : ContDiffOn ℝ 1 function region := by
    intro point hpoint
    exact (((hsmooth point (hsubset hpoint)).of_le (by norm_num)).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))).contDiffWithinAt
  have hpartialSmooth (index : SpatialIndex) (point : SpatialPoint) (hpoint : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (withinPartial normal index function) (closedUpperHalfSpace normal) point :=
    ((hsmooth point hpoint).fderivWithin_right hunique (by norm_num) hpoint.2).clm_apply
      contDiffWithinAt_const
  have hpartialContinuous (index : SpatialIndex) :
      ContinuousOn (withinPartial normal index function) compact :=
    fun point hpoint => (hpartialSmooth index point hpoint).continuousWithinAt.mono inter_subset_right
  have hpartialOn (index : SpatialIndex) :
      ContDiffOn ℝ 1 (withinPartial normal index function) region := by
    intro point hpoint
    exact ((hpartialSmooth index point (hsubset hpoint)).contDiffAt
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))).contDiffWithinAt
  have hsecondContinuous (index : SpatialIndex) :
      ContinuousOn (fderivWithin ℝ (withinPartial normal index function) (closedUpperHalfSpace normal))
        compact := by
    intro point hpoint
    exact ((hpartialSmooth index point hpoint).continuousWithinAt_fderivWithin hunique
      one_ne_zero hpoint.2).mono inter_subset_right
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hfunctionContinuous
  have hvalueTop : MemLp function ∞ (volume.restrict region) := memLp_top_of_bound
    (μ := volume.restrict region)
    ((hfunctionContinuous.mono hsubset).aestronglyMeasurable hopen.measurableSet) bound
    ((ae_restrict_mem hopen.measurableSet).mono fun point hpoint => hbound point (hsubset hpoint))
  have hweak : EllipticPdes.HasWeakFDerivOn ⟨region, hopen⟩ function
      (gradCLM (fun index => withinPartial normal index function)) volume := by
    apply (EllipticPdes.hasWeakFDerivOn_fderiv hfunctionOn).congr_ae (EventuallyEq.rfl) ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    rw [gradCLM_withinPartial, fderivWithin_of_mem_nhds
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))]
  refine ⟨⟨(fun index => withinPartial normal index function),
    (fun index => fderivWithin ℝ (withinPartial normal index function) (closedUpperHalfSpace normal)),
    hvalueTop, hweak, ?_, ?_, ?_⟩⟩
  · intro index
    exact memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (hpartialContinuous index) 6
  · intro index
    apply (EllipticPdes.hasWeakFDerivOn_fderiv (hpartialOn index)).congr_ae (EventuallyEq.rfl) ?_
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hpoint
    rw [fderivWithin_of_mem_nhds
      (closedUpperHalfSpace_mem_nhds normal (show 0 < point normal from hpoint.2))]
  · intro index
    exact memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (hsecondContinuous index) 2

/-- The one-sided weak H3 Hessian becomes L6 locally, giving H2 data for
each actual within first partial of a C1 scalar. -/
theorem exists_scalarH2Data_of_withinPartial_with_weak_H3
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (function : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (withinPartial normal first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hthirdL2 : ∀ first second direction, MemLp (third first second direction) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (index : SpatialIndex) :
    Nonempty (ScalarH2Data (openUpperHalfBall normal base radius)
      (isOpen_openUpperHalfBall normal base radius) (withinPartial normal index function)) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace normal
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hsubsetOuter : region ⊆ openUpperHalfBall normal base outerRadius := by
    intro point hpoint
    exact ⟨ball_subset_ball hradii.le hpoint.1, hpoint.2⟩
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall (hsubsetOuter hpoint).1, ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hpartialContinuous : ContinuousOn (withinPartial normal index function) compact := by
    intro point hpoint
    exact (((hfunction point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  obtain ⟨bound, hbound⟩ := hcompact.exists_bound_of_continuousOn hpartialContinuous
  have hvalueTop : MemLp (withinPartial normal index function) ∞ (volume.restrict region) := memLp_top_of_bound
    (μ := volume.restrict region)
    ((hpartialContinuous.mono hsubset).aestronglyMeasurable hopen.measurableSet) bound
    ((ae_restrict_mem hopen.measurableSet).mono fun point hpoint => hbound point (hsubset hpoint))
  obtain ⟨constant, hsix⟩ := exists_eLpNorm_six_le_halfBall normal base hbase hradius hradii
  have hhessianSix (second : SpatialIndex) : MemLp (hessian index second) 6 (volume.restrict region) :=
    (hsix _ _ (hhessianL2 index second) (hthirdL2 index second) (hthird index second)).1
  have hhessianLocal (second : SpatialIndex) : LocallyIntegrableOn (hessian index second) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hhessianSix second).integrable (by norm_num)).locallyIntegrable
  have hvalueLocal : LocallyIntegrableOn (withinPartial normal index function) region volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hvalueTop.mono_exponent (p := 2) (by simp)).integrable (by norm_num)).locallyIntegrable
  have hweak := (hasWeakGradOn_iff_hasWeakFDerivOn hopen hvalueLocal hhessianLocal).mp
    ((hhessian index).mono hsubsetOuter)
  refine ⟨⟨hessian index, (fun second => gradCLM (third index second)),
    hvalueTop, hweak, hhessianSix, ?_, ?_⟩⟩
  · intro second
    apply (hasWeakGradOn_iff_hasWeakFDerivOn hopen (hhessianLocal second)
      (fun direction => locallyIntegrableOn_of_locallyIntegrable_restrict
        (((hthirdL2 index second direction).mono_measure
          (Measure.restrict_mono_set volume hsubsetOuter)).integrable (by norm_num)).locallyIntegrable)).mp
    exact (hthird index second).mono hsubsetOuter
  · intro second
    exact (memLp_gradCLM_of_forall (by norm_num) (fun direction =>
      (hthirdL2 index second direction).mono_measure
        (Measure.restrict_mono_set volume hsubsetOuter))).1

/-- The actual within-gradient regularized source has H2 on a smaller
open upper half-ball. The scalar is C1 from the upper side and the
Hessian and third fields satisfy genuine weak derivative identities. -/
theorem coordinate_source_H2_of_C1Within_and_weak_H3
    (normal : SpatialIndex) (base : SpatialPoint) (hbase : base normal = 0)
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 coefficient (closedUpperHalfSpace normal) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 weight (closedUpperHalfSpace normal) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 regularizer (closedUpperHalfSpace normal) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 2 forcing (closedUpperHalfSpace normal) point)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace normal) point)
    (hessian : SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (third : SpatialIndex → SpatialIndex → SpatialIndex → SpatialPoint → ℝ)
    (hhessian : ∀ first, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (withinPartial normal first function) (hessian first))
    (hthird : ∀ first second, HasWeakGradOn (openUpperHalfBall normal base outerRadius)
      (hessian first second) (third first second))
    (hhessianL2 : ∀ first second, MemLp (hessian first second) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hthirdL2 : ∀ first second direction, MemLp (third first second direction) 2
      (volume.restrict (openUpperHalfBall normal base outerRadius)))
    (hcoercive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace normal,
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0) :
    Nonempty (ScalarH2Data (openUpperHalfBall normal base radius)
      (isOpen_openUpperHalfBall normal base radius)
      (RegularizedNorm.weightedCoordinateSourceWithin (closedUpperHalfSpace normal)
        coefficient weight regularizer forcing function scale)) := by
  let region := openUpperHalfBall normal base radius
  let compact := closedBall base outerRadius ∩ closedUpperHalfSpace normal
  let entry (first second : SpatialIndex) (point : SpatialPoint) := coefficient point first second
  let vector (index : SpatialIndex) := withinPartial normal index function
  let scaledRegularizer (point : SpatialPoint) := scale * regularizer point
  let scaledForcing (point : SpatialPoint) := scale * forcing point
  let radicand (point : SpatialPoint) :=
    (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      entry first second point * vector first point * vector second point) + scaledRegularizer point ^ 2
  have hopen : IsOpen region := isOpen_openUpperHalfBall normal base radius
  have hcompact : IsCompact compact := (isCompact_closedBall base outerRadius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj normal).continuous)
  have hsubset : region ⊆ compact := by
    intro point hpoint
    refine ⟨ball_subset_closedBall (ball_subset_ball hradii.le hpoint.1), ?_⟩
    change 0 ≤ point normal
    exact (show 0 < point normal from hpoint.2).le
  have hcompactSubset : closedBall base radius ∩ closedUpperHalfSpace normal ⊆ compact := by
    intro point hpoint
    exact ⟨closedBall_subset_closedBall hradii.le hpoint.1, hpoint.2⟩
  let : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hentry (first second : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 (entry first second) (closedUpperHalfSpace normal) point :=
    (tensorEntryMap first second).contDiff.contDiffAt.comp_contDiffWithinAt point (hcoefficient point hp)
  have hscaledRegularizer (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 scaledRegularizer (closedUpperHalfSpace normal) point :=
    contDiffWithinAt_const.mul (hregularizer point hp)
  have hscaledForcing (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 2 scaledForcing (closedUpperHalfSpace normal) point :=
    contDiffWithinAt_const.mul (hforcing point hp)
  let hcoefficientData (first second : SpatialIndex) : ScalarH2Data region hopen (entry first second) :=
    Classical.choice (exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
      (entry first second) (fun point hp => hentry first second point (hcompactSubset hp)))
  let hvectorData (index : SpatialIndex) : ScalarH2Data region hopen (vector index) :=
    Classical.choice (exists_scalarH2Data_of_withinPartial_with_weak_H3 normal base hbase hradius hradii
      function hfunction hessian third hhessian hthird hhessianL2 hthirdL2 index)
  obtain ⟨hregularizerData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
    scaledRegularizer (fun point hp => hscaledRegularizer point (hcompactSubset hp))
  obtain ⟨hweightData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
    weight (fun point hp => hweight point (hcompactSubset hp))
  obtain ⟨hforcingData⟩ := exists_scalarH2Data_of_contDiffWithinAt_two_halfBall normal base radius
    scaledForcing (fun point hp => hscaledForcing point (hcompactSubset hp))
  have hgradient : ContinuousOn (gradientWithin function (closedUpperHalfSpace normal)) compact := by
    change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
      (fderivWithin ℝ function (closedUpperHalfSpace normal) point)) compact
    apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
    intro point hp
    exact ((hfunction point hp).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace normal) one_ne_zero hp.2).mono inter_subset_right
  have hoperator : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point)) compact :=
    RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
      (fun point hp => (hcoefficient point hp).continuousWithinAt.mono inter_subset_right)
  have hradicandEq (point : SpatialPoint) : radicand point =
      ⟪Elliptic.matrixCLM (coefficient point) (gradientWithin function (closedUpperHalfSpace normal) point),
        gradientWithin function (closedUpperHalfSpace normal) point⟫ + scaledRegularizer point ^ 2 := by
    change (∑ first : SpatialIndex, ∑ second : SpatialIndex,
      coefficient point first second * withinPartial normal first function point *
        withinPartial normal second function point) + scaledRegularizer point ^ 2 = _
    simp_rw [← gradientWithin_coordinate_apply]
    rw [coordinate_quadratic_eq_inner]
  have hradicandContinuous : ContinuousOn radicand compact := by
    have hregularizerContinuous : ContinuousOn scaledRegularizer compact :=
      fun point hp => (hscaledRegularizer point hp).continuousWithinAt.mono inter_subset_right
    have h := ((hoperator.clm_apply hgradient).inner hgradient).add
      (hregularizerContinuous.pow 2)
    exact h.congr (fun point _ => hradicandEq point)
  have hradicandPositive (point : SpatialPoint) (hp : point ∈ compact) : 0 < radicand point := by
    rw [hradicandEq]
    exact add_pos_of_nonneg_of_pos (hcoercive point hp _) (sq_pos_of_ne_zero
      (mul_ne_zero hscale (hregularizerNonzero point hp)))
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hradicandContinuous hradicandPositive
  obtain ⟨upper, hupper⟩ := hcompact.exists_bound_of_continuousOn hradicandContinuous
  have hvalues : ∀ᵐ point ∂volume.restrict region, radicand point ∈ Icc lower upper := by
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact ⟨hlowerBound point (hsubset hp),
      (le_abs_self (radicand point)).trans (hupper point (hsubset hp))⟩
  have hresult := regularized_quadratic_source_H2 region hopen entry vector
    scaledRegularizer weight scaledForcing hcoefficientData hvectorData hregularizerData
    hweightData hforcingData hlower hvalues
  refine ⟨ScalarH2Data.ofEq ?_ hresult⟩
  funext point
  change weight point * Real.sqrt (radicand point) + scaledForcing point = _
  rw [hradicandEq]
  rfl

end JSPPenrose.WeakRegularizedSource
