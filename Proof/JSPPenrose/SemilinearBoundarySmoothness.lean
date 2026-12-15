module

public import JSPPenrose.HigherShiftedSource
public import JSPPenrose.H1SemilinearBoundaryC1
public import JSPPenrose.HigherHalfBallEmbedding

/-!
A genuine even reflected H1 solution of the regularized metric equation
has a smooth one-sided representative. The initial C1 representative and
H3 derivatives are consequences of the existing H1 bootstrap. Each
successive source order is then derived from the preceding solution
order by the nonlinear weak product and composition theorems, and the
linear boundary gain supplies the next solution order.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise

namespace JSPPenrose.BoundaryHigherRegularity

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource
open JSPPenrose.HalfBallSobolevAlgebra JSPPenrose.HalfBallHigherEmbedding

private theorem local_family_of_representative
    {normal : SpatialIndex} {base : SpatialPoint} {radius : ℝ} {order : ℕ}
    (function : SpatialPoint → ℝ) (value : L2D (openUpperHalfBall normal base radius))
    (hvalue : value =ᵐ[volume.restrict (openUpperHalfBall normal base radius)] function)
    (family : HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order value) :
    ∃ hmem : MemLp function 2 (volume.restrict (openUpperHalfBall normal base radius)),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall normal base radius) order (hmem.toLp function)) := by
  have hmem : MemLp function 2 (volume.restrict (openUpperHalfBall normal base radius)) :=
    (Lp.memLp value).ae_eq hvalue
  have hequal : value = hmem.toLp function := Lp.ext (hvalue.trans hmem.coeFn_toLp.symm)
  exact ⟨hmem, ⟨family.congr hequal⟩⟩

private theorem upper_after_ball
    (normal : SpatialIndex) (base : SpatialPoint) {outer middle radius : ℝ}
    (hmiddle : middle ≤ outer) (hradius : radius ≤ middle)
    (value : L2D (ball base outer)) :
    upperClass normal base middle radius (restrictBall base outer middle value) =
      upperClass normal base outer radius value := by
  exact BoundaryH3.restrictL2_extendL2_trans isOpen_ball.measurableSet isOpen_ball.measurableSet
    (isOpen_openUpperHalfBall normal base radius).measurableSet
    (inter_subset_left.trans (ball_subset_ball hradius)) (ball_subset_ball hmiddle) value

private theorem even_restricted_class
    (base : SpatialPoint) (hbase : base 0 = 0) {radius outerRadius : ℝ}
    (hradii : radius ≤ outerRadius) (value : L2D (ball base outerRadius))
    (heven : (fun point => value (reflection 0 point)) =ᵐ[volume.restrict (ball base outerRadius)] value) :
    (fun point => restrictBall base outerRadius radius value (reflection 0 point))
      =ᵐ[volume.restrict (ball base radius)] restrictBall base outerRadius radius value := by
  have hrep : (restrictBall base outerRadius radius value : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball base radius)] value :=
    coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball hradii) value
  have hpre : reflection (0 : SpatialIndex) ⁻¹' ball base radius = ball base radius := by
    ext point
    simp only [mem_preimage, mem_ball, reflection_dist_center 0 base hbase]
  have hmeasure : MeasurePreserving (reflection (0 : SpatialIndex))
      (volume.restrict (ball base radius)) (volume.restrict (ball base radius)) := by
    have h := (reflection (0 : SpatialIndex)).measurePreserving.restrict_preimage
      (s := ball base radius) isOpen_ball.measurableSet
    rwa [hpre] at h
  have hpullback :
      (fun point => restrictBall base outerRadius radius value (reflection 0 point))
        =ᵐ[volume.restrict (ball base radius)] (fun point => value (reflection 0 point)) :=
    hmeasure.quasiMeasurePreserving.ae_eq_comp hrep
  have hevenSmall : (fun point => value (reflection 0 point))
      =ᵐ[volume.restrict (ball base radius)] value :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii) heven
  exact hpullback.trans (hevenSmall.trans hrep.symm)

/-- Full one-sided smoothness of the same representative obtained from
the genuine H1 weak solution. No source Sobolev regularity is assumed. -/
theorem exists_smooth_representative_of_regularized_H1_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) (hbase : base 0 = 0)
    {radius representativeRadius h3Radius middleRadius sourceRadius h2Radius outerRadius : ℝ}
    (hradius : 0 < radius) (hrepresentative : radius < representativeRadius)
    (hfirst : representativeRadius < h3Radius) (hinner : h3Radius < middleRadius)
    (hmiddle : middleRadius < sourceRadius) (hsourceRadius : sourceRadius < h2Radius)
    (houter : h2Radius < outerRadius)
    (thirdCoefficients : BoundaryH3.BoundaryThirdDerivativeCoefficients operator base h3Radius middleRadius)
    (principal coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hprincipal : ∀ point ∈ ball base outerRadius,
      operator.a point = reflectedMatrix 0 principal point)
    (hprincipalSmooth : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ principal (closedUpperHalfSpace 0) point)
    (hprincipalPositive : ∀ point ∈ closedBall base outerRadius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      0 < principal point 0 0)
    (hmixed : ∀ row column, ¬(row = (0 : SpatialIndex) ↔ column = 0) →
      ∀ point ∈ ball base outerRadius, point 0 = 0 → principal point row column = 0)
    (hcoefficient : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ContDiffWithinAt ℝ ∞ shift (closedUpperHalfSpace 0) point)
    (hsymmetric : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hregularizerNonzero : ∀ point ∈ closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
      regularizer point ≠ 0)
    (function source : L2D (ball base outerRadius))
    (gradient : SpatialIndex → L2D (ball base outerRadius))
    (hgradient : ∀ index, HasWeakDerivOn (ball base outerRadius) index function (gradient index))
    (heven : (fun point => function (reflection 0 point))
      =ᵐ[volume.restrict (ball base outerRadius)] function)
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base outerRadius)]
      evenExtension 0 (fun point => weight point * RegularizedNorm.metricValue
        (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => gradient index point) + shift point)
        (regularizer point) + forcing point))
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      source function (fun index => gradient index)) :
    ∃ representative : SpatialPoint → ℝ,
      representative =ᵐ[volume.restrict (openUpperHalfBall 0 base radius)] function ∧
      (∀ index, withinPartial 0 index representative
        =ᵐ[volume.restrict (openUpperHalfBall 0 base radius)] gradient index) ∧
      ∀ point ∈ ball base radius ∩ closedUpperHalfSpace (0 : SpatialIndex),
        ContDiffWithinAt ℝ ∞ representative (closedUpperHalfSpace 0) point := by
  have hrepPositive : 0 < representativeRadius := hradius.trans hrepresentative
  have hh3Positive : 0 < h3Radius := hrepPositive.trans hfirst
  have hrepH2 : representativeRadius < h2Radius := ((hfirst.trans hinner).trans hmiddle).trans hsourceRadius
  have hrepOuter : representativeRadius < outerRadius := hrepH2.trans houter
  have hh3Outer : h3Radius < outerRadius := ((hinner.trans hmiddle).trans hsourceRadius).trans houter
  have hcoefficientOne := fun point hp => (hcoefficient point hp).of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hweightOne := fun point hp => (hweight point hp).of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hregularizerOne := fun point hp => (hregularizer point hp).of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hforcingOne := fun point hp => (hforcing point hp).of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  have hshiftOne := fun point hp => (hshift point hp).of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by simp)
  obtain ⟨representative, hC1Closed, hrep, hpartialRep, hC1⟩ :=
    exists_boundary_C1_representative_of_regularized_H1_solution operator hoperator htransport hzeroth
      base hbase hrepPositive hfirst hinner hmiddle hsourceRadius houter thirdCoefficients
      coefficient weight regularizer forcing shift hcoefficientOne hweightOne hregularizerOne hforcingOne
      hshiftOne hsymmetric hpositive hregularizerNonzero function source gradient hgradient hsource hsolution
  obtain ⟨hessian, third, hhessian, hthird⟩ :=
    exists_upper_third_derivatives_of_regularized_H1_solution operator hoperator htransport hzeroth
      base hbase hh3Positive hinner hmiddle hsourceRadius houter thirdCoefficients coefficient weight regularizer
      forcing shift hcoefficientOne hweightOne hregularizerOne hforcingOne hshiftOne hsymmetric hpositive
      hregularizerNonzero function source gradient hgradient hsource hsolution
  have hfullWeak : HasWeakGradOn (ball base outerRadius) function (fun index => gradient index) := by
    intro test htest hsupport htarget index
    exact hgradient index test htest hsupport htarget
  let fullSolution : H1amb (ball base outerRadius) := WithLp.toLp 2 (Fin.cons function gradient)
  have hclass (value : L2D (ball base outerRadius)) : (Lp.memLp value).toLp value = value :=
    Lp.ext (Lp.memLp value).coeFn_toLp
  have hfullSolution : IsLocalWeakSolution operator (ball base outerRadius) fullSolution source := by
    simpa only [hclass] using isLocalWeakSolution_of_localWeakSol operator (Lp.memLp function)
      (fun index => Lp.memLp (gradient index)) (Lp.memLp source) hfullWeak hsolution
  let analyticSource : SpatialPoint → ℝ := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point))
    (gradientWithin representative (closedUpperHalfSpace 0) point + shift point)
    (regularizer point) + forcing point
  have hsourceRep : source =ᵐ[volume.restrict (openUpperHalfBall 0 base representativeRadius)] analyticSource := by
    have hsubset : openUpperHalfBall 0 base representativeRadius ⊆ ball base outerRadius :=
      inter_subset_left.trans (ball_subset_ball hrepOuter.le)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hsource,
      Filter.eventually_all.mpr hpartialRep,
      ae_restrict_mem (isOpen_openUpperHalfBall 0 base representativeRadius).measurableSet]
      with point hs hg hp
    rw [hs, evenExtension, signedExtension_of_nonneg 0 1 _ (show 0 < point 0 from hp.2).le]
    have hvector : (WithLp.toLp 2 (fun index => gradient index point) : SpatialPoint) =
        gradientWithin representative (closedUpperHalfSpace 0) point := by
      ext index
      simpa only [PiLp.toLp_apply, gradientWithin_coordinate_apply] using (hg index).symm
    rw [hvector]
  have hbaseRegular : LocalHalfBallHk 0 base representativeRadius 3 representative := by
    let upper := openUpperHalfBall 0 base h3Radius
    have hupperOuter : upper ⊆ ball base outerRadius := inter_subset_left.trans (ball_subset_ball hh3Outer.le)
    have hfunctionMem := (Lp.memLp function).mono_measure (Measure.restrict_mono hupperOuter le_rfl)
    have hgradientMem (index : SpatialIndex) := (Lp.memLp (gradient index)).mono_measure
      (Measure.restrict_mono hupperOuter le_rfl)
    let firstClass (index : SpatialIndex) := (hgradientMem index).toLp (gradient index)
    have hfirstWeak (index : SpatialIndex) : HasWeakDerivOn upper index (hfunctionMem.toLp function)
        (firstClass index) := JSPPenrose.hasWeakDerivOn_of_hasWeakGradOn_toLp hfunctionMem hgradientMem
      (hfullWeak.mono hupperOuter) index
    have hsecondWeak (first second : SpatialIndex) : HasWeakDerivOn upper first
        (firstClass second) (hessian first second) := by
      intro test htest hsupport htarget
      have h := hhessian second test htest hsupport htarget first
      have heq : (∫ point in upper, firstClass second point * partialD first test point) =
          ∫ point in upper, gradient second point * partialD first test point :=
        integral_congr_ae ((hgradientMem second).coeFn_toLp.mono fun point hp =>
          congrArg (fun number : ℝ => number * partialD first test point) hp)
      rw [heq]
      exact h
    have hthirdWeak (first second last : SpatialIndex) : HasWeakDerivOn upper last
        (hessian first second) (third first second last) := by
      intro test htest hsupport htarget
      exact hthird first second test htest hsupport htarget last
    let secondFamily (first second : SpatialIndex) : HasIteratedWeakDerivOn upper 1 (hessian first second) :=
      HasIteratedWeakDerivOn.ofDeriv (hthirdWeak first second)
        (fun last => HasIteratedWeakDerivOn.zero (third first second last))
    let firstFamily (second : SpatialIndex) : HasIteratedWeakDerivOn upper 2 (firstClass second) :=
      HasIteratedWeakDerivOn.ofDeriv (fun first => hsecondWeak first second) (fun first => secondFamily first second)
    let family : HasIteratedWeakDerivOn upper 3 (hfunctionMem.toLp function) :=
      HasIteratedWeakDerivOn.ofDeriv hfirstWeak firstFamily
    intro small hsmall hsmallRep
    have hsmallH3 : small < h3Radius := hsmallRep.trans hfirst
    let value := restrictL2 (Ω := openUpperHalfBall 0 base small)
      (extendL2 (isOpen_openUpperHalfBall 0 base h3Radius).measurableSet (hfunctionMem.toLp function))
    have hsmallSubset : openUpperHalfBall 0 base small ⊆ upper :=
      inter_subset_inter_left _ (ball_subset_ball hsmallH3.le)
    have hclassRep : (hfunctionMem.toLp function : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (openUpperHalfBall 0 base small)] (function : SpatialPoint → ℝ) :=
      ae_restrict_of_ae_restrict_of_subset hsmallSubset hfunctionMem.coeFn_toLp
    have hrepSmall : representative =ᵐ[volume.restrict (openUpperHalfBall 0 base small)]
        (function : SpatialPoint → ℝ) := ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hsmallRep.le)) hrep
    have hvalue : value =ᵐ[volume.restrict (openUpperHalfBall 0 base small)] representative :=
      (coeFn_restrictL2_extendL2_of_subset (isOpen_openUpperHalfBall 0 base h3Radius).measurableSet
        (isOpen_openUpperHalfBall 0 base small).measurableSet hsmallSubset _).trans
        (hclassRep.trans hrepSmall.symm)
    exact local_family_of_representative representative value hvalue (family.restrict
      (isOpen_openUpperHalfBall 0 base h3Radius).measurableSet
      (isOpen_openUpperHalfBall 0 base small).measurableSet hsmallSubset)
  have hregular : ∀ order : ℕ, LocalHalfBallHk 0 base representativeRadius (order + 3) representative := by
    intro order
    induction order with
    | zero => exact hbaseRegular
    | succ order ih =>
      intro small hsmall hsmallRep
      let dataRadius := (small + representativeRadius) / 2
      let linearRadius := (small + dataRadius) / 2
      have hsmallLinear : small < linearRadius := by dsimp only [linearRadius, dataRadius]; linarith
      have hlinearData : linearRadius < dataRadius := by dsimp only [linearRadius, dataRadius]; linarith
      have hdataRep : dataRadius < representativeRadius := by dsimp only [dataRadius]; linarith
      have hdataPositive : 0 < dataRadius := hsmall.trans (hsmallLinear.trans hlinearData)
      have hlinearOuter : linearRadius < outerRadius := (hlinearData.trans hdataRep).trans hrepOuter
      have hdataH2 : dataRadius < h2Radius := hdataRep.trans hrepH2
      have hdataSubset : closedBall base dataRadius ∩ closedUpperHalfSpace (0 : SpatialIndex) ⊆
          closedBall base h2Radius ∩ closedUpperHalfSpace (0 : SpatialIndex) :=
        inter_subset_inter_left _ (closedBall_subset_closedBall hdataH2.le)
      obtain ⟨hdataMem, hdataFamily⟩ := ih dataRadius hdataPositive hdataRep
      have hsourceHigher := shifted_metric_source_local_Hk order 0 base hbase dataRadius
        coefficient weight regularizer forcing representative shift
        (fun point hp => hcoefficient point (hdataSubset hp))
        (fun point hp => hweight point (hdataSubset hp))
        (fun point hp => hregularizer point (hdataSubset hp))
        (fun point hp => hforcing point (hdataSubset hp))
        (fun point hp => hshift point (hdataSubset hp))
        (fun point hp => hC1 point ⟨closedBall_subset_ball hdataRep hp.1, hp.2⟩)
        hdataMem (Classical.choice hdataFamily)
        (fun point hp vector => by
          by_cases hv : vector = 0
          · subst vector; simp
          · exact (hpositive point (hdataSubset hp) vector hv).le)
        (fun point hp => hregularizerNonzero point (hdataSubset hp))
      obtain ⟨hsourceMem, hsourceFamily⟩ := hsourceHigher linearRadius
        (hsmall.trans hsmallLinear) hlinearData
      let restrictedSolution := ballSolution base outerRadius linearRadius fullSolution
      let restrictedSource := restrictBall base outerRadius linearRadius source
      obtain ⟨_hessian, _hhessian, hrestrictedSolution, _h2⟩ :=
        exists_inner_ball_H2 operator hoperator base hlinearOuter fullSolution source hfullSolution
      have hsourceClass : hsourceMem.toLp analyticSource =
          restrictUpper 0 base linearRadius restrictedSource := by
        apply Lp.ext
        have hrestrict := coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
          (isOpen_openUpperHalfBall 0 base linearRadius).measurableSet
          (inter_subset_left.trans (ball_subset_ball hlinearOuter.le)) source
        have hrepSource : (source : SpatialPoint → ℝ)
            =ᵐ[volume.restrict (openUpperHalfBall 0 base linearRadius)] analyticSource :=
          ae_restrict_of_ae_restrict_of_subset
          (inter_subset_inter_left _ (ball_subset_ball (hlinearData.trans hdataRep).le)) hsourceRep
        have hupperEq : restrictUpper 0 base linearRadius restrictedSource =
            upperClass 0 base outerRadius linearRadius source :=
          upper_after_ball 0 base hlinearOuter.le le_rfl source
        rw [hupperEq]
        exact hsourceMem.coeFn_toLp.trans (hrepSource.symm.trans hrestrict.symm)
      obtain ⟨higher⟩ := linear_boundary_gain_all_orders (order + 2) operator hoperator htransport hzeroth
        0 base hbase small linearRadius hsmall hsmallLinear principal
        (fun point hp => hprincipalSmooth point
          ⟨closedBall_subset_closedBall hlinearOuter.le hp.1, hp.2⟩)
        (fun row column hne point hp hz => hmixed row column hne point
          (ball_subset_ball hlinearOuter.le hp) hz)
        (fun point hp => hprincipalPositive point
          ⟨closedBall_subset_closedBall hlinearOuter.le hp.1, hp.2⟩)
        (fun point hp => hprincipal point (ball_subset_ball hlinearOuter.le hp))
        restrictedSolution restrictedSource hrestrictedSolution
        (even_restricted_class base hbase hlinearOuter.le function heven)
        ((Classical.choice hsourceFamily).congr hsourceClass)
      have hclass : upperClass 0 base linearRadius small (restrictedSolution 0) =
          upperClass 0 base outerRadius small function := by
        change upperClass 0 base linearRadius small (restrictBall base outerRadius linearRadius function) = _
        exact upper_after_ball 0 base hlinearOuter.le hsmallLinear.le function
      have hvalue : upperClass 0 base linearRadius small (restrictedSolution 0)
          =ᵐ[volume.restrict (openUpperHalfBall 0 base small)] representative := by
        rw [hclass]
        have hrepSmall : representative =ᵐ[volume.restrict (openUpperHalfBall 0 base small)]
            (function : SpatialPoint → ℝ) := ae_restrict_of_ae_restrict_of_subset
          (inter_subset_inter_left _ (ball_subset_ball hsmallRep.le)) hrep
        exact (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet
          (isOpen_openUpperHalfBall 0 base small).measurableSet
          (inter_subset_left.trans (ball_subset_ball ((hsmallRep.trans hrepH2).trans houter).le)) function).trans
          hrepSmall.symm
      exact local_family_of_representative representative _ hvalue (by
        convert higher using 1 <;> omega)
  refine ⟨representative, ?_, ?_, ?_⟩
  · exact ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hrepresentative.le)) hrep
  · intro index
    exact ae_restrict_of_ae_restrict_of_subset
      (inter_subset_inter_left _ (ball_subset_ball hrepresentative.le)) (hpartialRep index)
  · intro point hpoint
    apply contDiffWithinAt_infty.mpr
    intro order
    let dataRadius := (radius + representativeRadius) / 2
    have hdataPositive : 0 < dataRadius := by dsimp only [dataRadius]; linarith
    have hradiusData : radius < dataRadius := by dsimp only [dataRadius]; linarith
    have hdataRep : dataRadius < representativeRadius := by dsimp only [dataRadius]; linarith
    obtain ⟨hmem, family⟩ := hregular order dataRadius hdataPositive hdataRep
    have hfamily : HasIteratedWeakDerivOn (openUpperHalfBall 0 base dataRadius) (order + 2)
        (hmem.toLp representative) := (Classical.choice family).mono (by omega)
    exact contDiffWithinAt_of_halfBall_hasIteratedWeakDerivOn order 0 base hbase hradius hradiusData
      (hmem.toLp representative) hfamily (Subset.rfl) representative
      (fun other hp => (hC1 other ⟨closedBall_subset_ball hdataRep hp.1, hp.2⟩).continuousWithinAt.mono
        inter_subset_right) hmem.coeFn_toLp hpoint

end JSPPenrose.BoundaryHigherRegularity
