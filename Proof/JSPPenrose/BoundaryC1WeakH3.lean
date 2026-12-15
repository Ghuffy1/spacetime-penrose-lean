module

public import JSPPenrose.HalfBallWeakSourceH1
public import JSPPenrose.BoundaryThirdDerivatives
public import JSPPenrose.BoundaryThirdDerivativeCoefficients

/-!
Genuine upper H3 derivatives for a C1 scalar solving the reflected shifted
semilinear equation. The first linear H2 estimate supplies the weak
Hessian. That Hessian supplies H1 regularity of the actual nonlinear
source before the differentiated boundary estimate is applied.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.BoundaryH3

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource

theorem exists_C1_shifted_reflected_third_weak_derivatives
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius middleRadius sourceRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hinner : radius < middleRadius)
    (hmiddle : middleRadius < sourceRadius) (hsource : sourceRadius < h2Radius)
    (houter : h2Radius < outerRadius)
    (coefficients : BoundaryThirdDerivativeCoefficients operator base radius middleRadius)
    (coefficient : TensorField) (weight regularizer forcing lift function : SpatialPoint → ℝ)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hweight : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hforcing : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hlift : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 2 lift (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hfunction : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ 1 function (closedUpperHalfSpace (0 : SpatialIndex)) point)
    (hcoercive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ∀ value : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) value, value⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      regularizer point ≠ 0)
    (scale : ℝ) (hscale : scale ≠ 0)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (evenExtension 0 (RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
        coefficient weight regularizer forcing lift function scale))
      (evenExtension 0 function)
      (gradientExtension 0 (fun index => withinPartial 0 index function))) :
    ∃ hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius),
      ∃ third : SpatialIndex → SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 base radius),
        (∀ first, HasWeakGradOn (openUpperHalfBall 0 base radius) (withinPartial 0 first function)
          (fun direction => (hessian direction first : SpatialPoint → ℝ))) ∧
        (∀ first second, HasWeakGradOn (openUpperHalfBall 0 base radius) (hessian first second)
          (fun direction => (third first second direction : SpatialPoint → ℝ))) := by
  let source := RegularizedNorm.shiftedWeightedCoordinateSourceWithin (closedUpperHalfSpace 0)
    coefficient weight regularizer forcing lift function scale
  let outer := ball base outerRadius
  let h2Compact := closedBall base h2Radius
  let h2Upper := openUpperHalfBall 0 base h2Radius
  let h2UpperCompact := h2Compact ∩ closedUpperHalfSpace (0 : SpatialIndex)
  let sourceBall := ball base sourceRadius
  let upper := openUpperHalfBall 0 base radius
  have hsourcePositive : 0 < sourceRadius := (hradius.trans hinner).trans hmiddle
  have hfunctionOn : ContDiffOn ℝ 1 function
      (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
    fun point hpoint => (hfunction point hpoint).mono inter_subset_right
  have hpartialContinuous (index : SpatialIndex) :
      ContinuousOn (withinPartial 0 index function)
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
    fun point hpoint => (((hfunction point hpoint).continuousWithinAt_fderivWithin
      (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2).clm_apply
        continuousWithinAt_const).mono inter_subset_right
  have hupperOuter : openUpperHalfBall 0 base outerRadius ⊆
      closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex) := by
    intro point hpoint
    refine ⟨ball_subset_closedBall hpoint.1, ?_⟩
    change 0 ≤ point (0 : SpatialIndex)
    exact (show 0 < point (0 : SpatialIndex) from hpoint.2).le
  have hcompactOuter : IsCompact (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
    (isCompact_closedBall base outerRadius).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hvalueUpper : MemLp function 2 (volume.restrict (openUpperHalfBall 0 base outerRadius)) :=
    memLp_of_continuousOn_compact (isOpen_openUpperHalfBall 0 base outerRadius).measurableSet
      hcompactOuter hupperOuter hfunctionOn.continuousOn 2
  have hgradientUpper (index : SpatialIndex) : MemLp (withinPartial 0 index function) 2
      (volume.restrict (openUpperHalfBall 0 base outerRadius)) :=
    memLp_of_continuousOn_compact (isOpen_openUpperHalfBall 0 base outerRadius).measurableSet
      hcompactOuter hupperOuter (hpartialContinuous index) 2
  have hvalueMem : MemLp (evenExtension 0 function) 2 (volume.restrict outer) :=
    (memLp_evenExtension_norm_sq_on_ball 0 outerRadius base hbase hvalueUpper).choose
  have hgradientMem (index : SpatialIndex) : MemLp
      (gradientExtension 0 (fun index => withinPartial 0 index function) index) 2 (volume.restrict outer) :=
    (memLp_gradientExtension_norm_sq_on_ball 0 index outerRadius base hbase
      (fun index => withinPartial 0 index function) (hgradientUpper index)).choose
  have hgradientWeak : HasWeakGradOn outer (evenExtension 0 function)
      (gradientExtension 0 (fun index => withinPartial 0 index function)) := by
    have hweak := hasWeakGradOn_evenExtension_halfBall 0 outerRadius base hbase hfunctionOn
    have hnonzero : ∀ᵐ point ∂(volume : Measure SpatialPoint), point (0 : SpatialIndex) ≠ 0 :=
      measure_eq_zero_iff_ae_notMem.mp (volume_interface (0 : SpatialIndex))
    apply hweak.congr_ae Filter.EventuallyEq.rfl
    intro index
    filter_upwards [ae_restrict_of_ae hnonzero] with point hnotzero
    change signedExtension 0 (reflectionSign 0 index) (partialD index function) point =
      signedExtension 0 (reflectionSign 0 index) (withinPartial 0 index function) point
    by_cases hnonnegative : 0 ≤ point (0 : SpatialIndex)
    · simp only [signedExtension_of_nonneg 0 _ _ hnonnegative]
      rw [withinPartial_eq_partialDerivative 0 index function (lt_of_le_of_ne hnonnegative (Ne.symm hnotzero))]
      rfl
    · have hnegative : point (0 : SpatialIndex) < 0 := lt_of_not_ge hnonnegative
      simp only [signedExtension_of_neg 0 _ _ hnegative]
      have hreflected : 0 < reflection (0 : SpatialIndex) point 0 := by
        rw [reflection_apply_normal]
        exact neg_pos.mpr hnegative
      rw [withinPartial_eq_partialDerivative 0 index function hreflected]
      rfl
  have hsourceContinuous : ContinuousOn source
      (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
    let shifted := fun point => function point + scale * lift point
    have hshifted (point : SpatialPoint) (hpoint : point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace 0) :
        ContDiffWithinAt ℝ 1 shifted (closedUpperHalfSpace (0 : SpatialIndex)) point :=
      (hfunction point hpoint).add (contDiffWithinAt_const.mul ((hlift point hpoint).of_le (by norm_num)))
    have hgradientContinuous : ContinuousOn (gradientWithin shifted (closedUpperHalfSpace (0 : SpatialIndex)))
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) := by
      change ContinuousOn (fun point => (InnerProductSpace.toDual ℝ SpatialPoint).symm
        (fderivWithin ℝ shifted (closedUpperHalfSpace (0 : SpatialIndex)) point)) _
      apply (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      intro point hpoint
      exact ((hshifted point hpoint).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hpoint.2).mono inter_subset_right
    have hoperatorContinuous : ContinuousOn (fun point => Elliptic.matrixCLM (coefficient point))
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
      RegularizedNorm.matrixOperatorMap.continuous.comp_continuousOn
        (fun point hpoint => (hcoefficient point hpoint).continuousWithinAt.mono inter_subset_right)
    have hquadratic : ContinuousOn (fun point =>
        inner ℝ (Elliptic.matrixCLM (coefficient point)
          (gradientWithin shifted (closedUpperHalfSpace (0 : SpatialIndex)) point))
          (gradientWithin shifted (closedUpperHalfSpace (0 : SpatialIndex)) point))
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
      (hoperatorContinuous.clm_apply hgradientContinuous).inner (𝕜 := ℝ) hgradientContinuous
    have hscaled : ContinuousOn (fun point => scale * regularizer point)
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
      continuousOn_const.mul
        (fun point hpoint => (hregularizer point hpoint).continuousWithinAt.mono inter_subset_right)
    have hweightContinuous : ContinuousOn weight
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
      fun point hpoint => (hweight point hpoint).continuousWithinAt.mono inter_subset_right
    have hforcingContinuous : ContinuousOn forcing
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
      fun point hpoint => (hforcing point hpoint).continuousWithinAt.mono inter_subset_right
    have hresult : ContinuousOn (fun point => weight point * Real.sqrt
        (inner ℝ (Elliptic.matrixCLM (coefficient point)
          (gradientWithin shifted (closedUpperHalfSpace (0 : SpatialIndex)) point))
          (gradientWithin shifted (closedUpperHalfSpace (0 : SpatialIndex)) point) +
            (scale * regularizer point) ^ 2) + scale * forcing point)
        (closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex)) :=
      (hweightContinuous.mul ((hquadratic.add (hscaled.pow 2)).sqrt)).add
        (continuousOn_const.mul hforcingContinuous)
    exact hresult
  have hsourceUpper : MemLp source 2 (volume.restrict (openUpperHalfBall 0 base outerRadius)) :=
    memLp_of_continuousOn_compact (isOpen_openUpperHalfBall 0 base outerRadius).measurableSet
      hcompactOuter hupperOuter hsourceContinuous 2
  have hsourceMem : MemLp (evenExtension 0 source) 2 (volume.restrict outer) :=
    (memLp_evenExtension_norm_sq_on_ball 0 outerRadius base hbase hsourceUpper).choose
  let valueClass := hvalueMem.toLp (evenExtension 0 function)
  let gradientClass (index : SpatialIndex) := (hgradientMem index).toLp
    (gradientExtension 0 (fun index => withinPartial 0 index function) index)
  let sourceClass := hsourceMem.toLp (evenExtension 0 source)
  let U : H1amb outer := WithLp.toLp 2 (Fin.cons valueClass gradientClass)
  have hlocal : IsLocalWeakSolution operator outer U sourceClass :=
    isLocalWeakSolution_of_localWeakSol operator hvalueMem hgradientMem hsourceMem hgradientWeak hsolution
  obtain ⟨_h2Constant, _hh2Constant, h2Estimate⟩ :=
    interior_H2_estimate_W12_of_isLipCoeff (n := 2) operator isOpen_ball hoperator
      (isCompact_closedBall base h2Radius) (closedBall_subset_ball houter)
  have h2 (first second : SpatialIndex) : ∃ value : L2D h2Compact,
      HasWeakDerivOn h2Compact first
        (restrictL2 (Ω := h2Compact) (extendL2 isOpen_ball.measurableSet (gradientClass second))) value := by
    obtain ⟨value, hweak, -⟩ := h2Estimate U sourceClass hlocal first second
    refine ⟨value, ?_⟩
    have hcomponent : U second.succ = gradientClass second := rfl
    simpa only [hcomponent] using hweak
  choose hessianCompact hhessianCompact using h2
  let hessianH2 (first second : SpatialIndex) : L2D h2Upper :=
    restrictL2 (Ω := h2Upper) (extendL2 isClosed_closedBall.measurableSet (hessianCompact first second))
  have hhessianH2 (second : SpatialIndex) : HasWeakGradOn h2Upper (withinPartial 0 second function)
      (fun first => (hessianH2 first second : SpatialPoint → ℝ)) := by
    have hupperSubset : h2Upper ⊆ h2Compact := inter_subset_left.trans ball_subset_closedBall
    have hupperOuterSubset : h2Upper ⊆ outer :=
      inter_subset_left.trans (ball_subset_ball houter.le)
    have hgradientRep :
        (restrictL2 (Ω := h2Compact) (extendL2 isOpen_ball.measurableSet (gradientClass second))
          : SpatialPoint → ℝ) =ᵐ[volume.restrict h2Upper] withinPartial 0 second function := by
      have hrestrict := ae_restrict_of_ae_restrict_of_subset hupperSubset
        (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
          (closedBall_subset_ball houter) (gradientClass second))
      have hrep := ae_restrict_of_ae_restrict_of_subset hupperOuterSubset (hgradientMem second).coeFn_toLp
      filter_upwards [hrestrict, hrep, ae_restrict_mem (isOpen_openUpperHalfBall 0 base h2Radius).measurableSet]
        with point hrestrictPoint hrepPoint hpoint
      rw [hrestrictPoint, hrepPoint, gradientExtension,
        signedExtension_of_nonneg 0 _ _ (show 0 < point 0 from hpoint.2).le]
    intro test htest hsupport hsubset first
    have hweak := weakDerivativeOn_restrict_of_ae_eq hupperSubset first hgradientRep (hhessianCompact first second)
    have hrep := coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet
      (isOpen_openUpperHalfBall 0 base h2Radius).measurableSet hupperSubset (hessianCompact first second)
    have hright : (∫ point in h2Upper, hessianH2 first second point * test point) =
        ∫ point in h2Upper, hessianCompact first second point * test point :=
      integral_congr_ae (hrep.mono fun point hpoint => by dsimp only; rw [hpoint])
    change (∫ point in h2Upper, withinPartial 0 second function point * partialD first test point) =
      -(∫ point in h2Upper, hessianH2 first second point * test point)
    rw [hright]
    exact hweak test htest hsupport hsubset
  have hcoefficientH2 (point : SpatialPoint) (hpoint : point ∈ h2UpperCompact) :=
    hcoefficient point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩
  have hweightH2 (point : SpatialPoint) (hpoint : point ∈ h2UpperCompact) :=
    hweight point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩
  have hregularizerH2 (point : SpatialPoint) (hpoint : point ∈ h2UpperCompact) :=
    hregularizer point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩
  have hforcingH2 (point : SpatialPoint) (hpoint : point ∈ h2UpperCompact) :=
    hforcing point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩
  have hliftH2 (point : SpatialPoint) (hpoint : point ∈ h2UpperCompact) :=
    hlift point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩
  have hfunctionH2 (point : SpatialPoint) (hpoint : point ∈ h2UpperCompact) :=
    hfunction point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩
  obtain ⟨sourceGradient, hsourceGradientWeak, hsourceL2, hsourceGradientL2⟩ :=
    exists_reflected_halfBall_C1_shifted_source_weak_H1 0 base hbase hsourcePositive hsource
      coefficient weight regularizer forcing lift function hcoefficientH2 hweightH2 hregularizerH2
      hforcingH2 hliftH2 hfunctionH2 (fun first second => (hessianH2 second first : SpatialPoint → ℝ))
      hhessianH2 (fun first second => Lp.memLp (hessianH2 second first))
      (fun point hpoint => hcoercive point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩)
      (fun point hpoint => hregularizerNonzero point ⟨closedBall_subset_closedBall houter.le hpoint.1, hpoint.2⟩)
      scale hscale
  have hsourceOuter : sourceBall ⊆ outer := ball_subset_ball (hsource.trans houter).le
  have hvalueL2 := hvalueMem.mono_measure (Measure.restrict_mono hsourceOuter le_rfl)
  have hgradientL2 (index : SpatialIndex) := (hgradientMem index).mono_measure
    (Measure.restrict_mono hsourceOuter le_rfl)
  have hlocalGradient := hgradientWeak.mono hsourceOuter
  let localValue := hvalueL2.toLp (evenExtension 0 function)
  let localGradient (index : SpatialIndex) := (hgradientL2 index).toLp
    (gradientExtension 0 (fun index => withinPartial 0 index function) index)
  let localSource := hsourceL2.toLp (evenExtension 0 source)
  let localSourceGradient (index : SpatialIndex) := (hsourceGradientL2 index).toLp (sourceGradient index)
  have hlocalGradientClass (index : SpatialIndex) : HasWeakDerivOn sourceBall index localValue (localGradient index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hvalueL2 hgradientL2 hlocalGradient index
  have hlocalSourceClass (index : SpatialIndex) : HasWeakDerivOn sourceBall index localSource (localSourceGradient index) :=
    hasWeakDerivOn_of_hasWeakGradOn_toLp hsourceL2 hsourceGradientL2 hsourceGradientWeak index
  have hlocalSolution : LocalWeakSol sourceBall operator.a operator.b operator.c
      localSource localValue (fun index => localGradient index) :=
    localWeakSol_congr_representatives operator hvalueL2.coeFn_toLp.symm hsourceL2.coeFn_toLp.symm
      (fun index => (hgradientL2 index).coeFn_toLp.symm)
      (WeakComparison.localWeakSol_restrict hsourceOuter hsolution)
  let bound := ‖localSource‖ + ‖localValue‖ + (∑ index, ‖localGradient index‖) +
    ∑ index, ‖localSourceGradient index‖
  have hbound : 0 ≤ bound := by dsimp only [bound]; positivity
  have hgradientSum : 0 ≤ ∑ index : SpatialIndex, ‖localGradient index‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsourceGradientSum : 0 ≤ ∑ index : SpatialIndex, ‖localSourceGradient index‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hvalueBound : ‖localSource‖ + ‖localValue‖ ≤ bound := by dsimp only [bound]; linarith
  have hgradientBound (index : SpatialIndex) : ‖localGradient index‖ ≤ bound := by
    have hsingle : ‖localGradient index‖ ≤ ∑ next : SpatialIndex, ‖localGradient next‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg localSource, norm_nonneg localValue]
  have hsourceGradientBound (index : SpatialIndex) : ‖localSourceGradient index‖ ≤ bound := by
    have hsingle : ‖localSourceGradient index‖ ≤ ∑ next : SpatialIndex, ‖localSourceGradient next‖ :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ index)
    dsimp only [bound]
    linarith [norm_nonneg localSource, norm_nonneg localValue]
  obtain ⟨_constant, _hconstant, hthirdEstimate⟩ := exists_uniform_boundary_third_derivatives
    operator hoperator htransport hzeroth base hbase hradius.le hinner hmiddle coefficients
  obtain ⟨hessian, third, hhessian, hthird, -, -⟩ := hthirdEstimate localValue localSource
    localGradient localSourceGradient bound hbound hlocalGradientClass hlocalSourceClass
    hlocalSolution hvalueBound hgradientBound hsourceGradientBound
  refine ⟨hessian, third, ?_, hthird⟩
  intro second
  have hupperSource : upper ⊆ sourceBall := inter_subset_left.trans (ball_subset_ball (hinner.trans hmiddle).le)
  have hrep : (restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet (localGradient second))
      : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] withinPartial 0 second function := by
    have hrestrict := coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
      (isOpen_openUpperHalfBall 0 base radius).measurableSet hupperSource (localGradient second)
    have hlocalRep := ae_restrict_of_ae_restrict_of_subset hupperSource (hgradientL2 second).coeFn_toLp
    filter_upwards [hrestrict, hlocalRep, ae_restrict_mem (isOpen_openUpperHalfBall 0 base radius).measurableSet]
      with point hrestrictPoint hlocalPoint hpoint
    rw [hrestrictPoint, hlocalPoint, gradientExtension,
      signedExtension_of_nonneg 0 _ _ (show 0 < point 0 from hpoint.2).le]
  have hclass : HasWeakGradOn upper
      (restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet (localGradient second)))
      (fun first => (hessian first second : SpatialPoint → ℝ)) := by
    intro test htest hsupport hsubset first
    exact hhessian first second test htest hsupport hsubset
  exact hclass.congr_ae hrep (fun _ => Filter.EventuallyEq.rfl)

end

end JSPPenrose.BoundaryH3
