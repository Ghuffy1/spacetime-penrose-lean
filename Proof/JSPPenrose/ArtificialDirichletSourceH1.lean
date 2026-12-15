module

public import JSPPenrose.ArtificialDirichletH3
public import JSPPenrose.HalfBallUnboundedMetricWeakSource
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
The regularized metric source of a genuine upper H2 graph has a weak
upper H1 family. Its gradient may be unbounded. The fixed shift is C1,
and the regularizer is nonzero. All source derivatives stay on the upper
half-ball in this construction.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BigOperators Topology ContDiff ENNReal NNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Embedding EllipticPdes.Regularity
open JSPPenrose.NeumannReflection JSPPenrose.WeakRegularizedSource

theorem upper_metric_source_H1_of_H2
    (radius : ℝ) (hradius : 0 < radius)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 shift (closedUpperHalfSpace 0) point)
    (hsymmetric : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0)
    (gradient : SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (hessian : SpatialIndex → SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius))
    (hhessian : ∀ first second, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius)
      first (gradient second) (hessian first second)) :
    ∃ source : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      ∃ sourceGradient : SpatialIndex → L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
        ((source : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
          (fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
            (WithLp.toLp 2 (fun direction => gradient direction point) + shift point)
            (regularizer point) + forcing point)) ∧
        ∀ direction, HasWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius)
          direction source (sourceGradient direction) := by
  classical
  let region := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let upperSpace := closedUpperHalfSpace (0 : SpatialIndex)
  let compact := closedBall (0 : SpatialPoint) radius ∩ upperSpace
  have hopen : IsOpen region := isOpen_openUpperHalfBall 0 0 radius
  have hcompact : IsCompact compact := (isCompact_closedBall (0 : SpatialPoint) radius).inter_right
    (isClosed_le continuous_const (EuclideanSpace.proj (0 : SpatialIndex)).continuous)
  have hsubset : region ⊆ compact := by
    intro point hp
    refine ⟨ball_subset_closedBall hp.1, ?_⟩
    change (0 : ℝ) ≤ point (0 : SpatialIndex)
    exact (show (0 : ℝ) < point (0 : SpatialIndex) from hp.2).le
  letI : IsFiniteMeasure (volume.restrict region) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono hsubset).trans_lt hcompact.measure_lt_top⟩
  have hgradientWeak (index : SpatialIndex) : HasWeakGradOn region (gradient index)
      (fun direction => hessian direction index) := by
    intro test htest hsupport htarget direction
    exact hhessian direction index test htest hsupport htarget
  have hgradientFrechet (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨region, hopen⟩
      (gradient index) (gradCLM (fun direction => hessian direction index)) volume :=
    (hasWeakGradOn_iff_hasWeakFDerivOn hopen
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (gradient index)).integrable (by norm_num)).locallyIntegrable)
      (fun direction => locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (hessian direction index)).integrable (by norm_num)).locallyIntegrable)).mp
      (hgradientWeak index)
  have hshiftEntry (index : SpatialIndex) (point : SpatialPoint) (hp : point ∈ compact) :
      ContDiffWithinAt ℝ 1 (fun other => shift other index) upperSpace point := by
    change ContDiffWithinAt ℝ 1 ((EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ) ∘ shift)
      upperSpace point
    exact (EuclideanSpace.proj index : SpatialPoint →L[ℝ] ℝ).contDiff.contDiffAt.comp_contDiffWithinAt
      point (hshift point hp)
  have hshiftWeak (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨region, hopen⟩
      (fun point => shift point index) (fderivWithin ℝ (fun point => shift point index) upperSpace) volume := by
    have hclassical : ContDiffOn ℝ 1 (fun point => shift point index) region := by
      intro point hp
      exact ((hshiftEntry index point (hsubset hp)).contDiffAt
        (closedUpperHalfSpace_mem_nhds 0 hp.2)).contDiffWithinAt
    apply (EllipticPdes.hasWeakFDerivOn_fderiv hclassical).congr_ae Filter.EventuallyEq.rfl
    filter_upwards [ae_restrict_mem hopen.measurableSet] with point hp
    exact (fderivWithin_of_mem_nhds (closedUpperHalfSpace_mem_nhds 0 hp.2)).symm
  have hshiftMem (index : SpatialIndex) : MemLp (fun point => shift point index) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (fun point hp => (hshiftEntry index point hp).continuousWithinAt.mono inter_subset_right) 2
  have hshiftDerivativeMem (index : SpatialIndex) :
      MemLp (fderivWithin ℝ (fun point => shift point index) upperSpace) 2 (volume.restrict region) :=
    memLp_of_continuousOn_compact hopen.measurableSet hcompact hsubset
      (fun point hp => ((hshiftEntry index point hp).continuousWithinAt_fderivWithin
        (uniqueDiffOn_closedUpperHalfSpace 0) one_ne_zero hp.2).mono inter_subset_right) 2
  let vector := fun point => WithLp.toLp 2 (fun index => gradient index point) + shift point
  let vectorDerivative := fun index point => gradCLM (fun direction => hessian direction index) point +
    fderivWithin ℝ (fun point => shift point index) upperSpace point
  have hvector : MemLp vector 2 (volume.restrict region) := by
    apply memLp_piLp_iff.mpr
    intro index
    exact (Lp.memLp (gradient index)).add (hshiftMem index)
  have hvectorWeak (index : SpatialIndex) : EllipticPdes.HasWeakFDerivOn ⟨region, hopen⟩
      (fun point => vector point index) (vectorDerivative index) volume :=
    ((hgradientFrechet index).add (hshiftWeak index)).congr_ae
      (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl)
  have hvectorDerivative (index : SpatialIndex) : MemLp (vectorDerivative index) 2 (volume.restrict region) :=
    ((memLp_gradCLM_of_forall (by norm_num) (fun direction => Lp.memLp (hessian direction index))).1).add
      (hshiftDerivativeMem index)
  obtain ⟨hsourceWeak, hsourceMem, hsourceDerivativeMem⟩ :=
    halfBall_unbounded_metric_source_hasWeakFDerivOn 0 (by simp) radius hradius coefficient weight
      regularizer forcing vector vectorDerivative hcoefficient hweight hregularizer hforcing
      hvector hvectorWeak hvectorDerivative hsymmetric hpositive hnonzero
  let source := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point)) (vector point) (regularizer point) + forcing point
  obtain ⟨sourceGradient, hgradientMem, hsourceGradient⟩ :=
    exists_L2_coordinate_weak_gradient region hopen source _ hsourceDerivativeMem hsourceWeak
  exact ⟨hsourceMem.toLp source, fun direction => (hgradientMem direction).toLp (sourceGradient direction),
    hsourceMem.coeFn_toLp, fun direction => hasWeakDerivOn_of_hasWeakGradOn_toLp
      hsourceMem hgradientMem hsourceGradient direction⟩

theorem exists_upper_source_H1_of_odd_semilinear_solution
    {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 shift (closedUpperHalfSpace 0) point)
    (hsymmetric : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) radius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0)
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1) (fun point => weight point *
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
          (regularizer point) + forcing point)) :
    let upper := openUpperHalfBall 0 (0 : SpatialPoint) radius
    ∃ upperSource : L2D upper, ∃ sourceGradient : SpatialIndex → L2D upper,
      (∀ direction, HasWeakDerivOn upper direction upperSource (sourceGradient direction)) ∧
      ((BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius radius source : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)]
          signedExtension 0 (-1)
            (extendL2 (isOpen_openUpperHalfBall 0 (0 : SpatialPoint) radius).measurableSet upperSource)) := by
  classical
  let upper := openUpperHalfBall (0 : SpatialIndex) (0 : SpatialPoint) radius
  let hupper : MeasurableSet upper := (isOpen_openUpperHalfBall 0 0 radius).measurableSet
  let restrictBall := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius radius
  let restrictUpper := fun value : L2D (ball (0 : SpatialPoint) radius) =>
    restrictL2 (Ω := upper) (extendL2 isOpen_ball.measurableSet value)
  obtain ⟨hessian, hhessian, _hinnerSolution, _hinnerH2⟩ :=
    BoundaryHigherRegularity.exists_inner_ball_H2 operator hoperator (0 : SpatialPoint) hradii
      solution source hsolution
  let gradient := fun direction : SpatialIndex => restrictUpper (restrictBall (solution direction.succ))
  let upperHessian := fun first second : SpatialIndex => restrictUpper (hessian first second)
  have hupperHessian (first second : SpatialIndex) : HasWeakDerivOn upper first
      (gradient second) (upperHessian first second) :=
    hasWeakDerivOn_restrictL2 isOpen_ball.measurableSet hupper inter_subset_left first (hhessian first second)
  obtain ⟨upperSource, sourceGradient, hsourceRep, hsourceGradient⟩ := upper_metric_source_H1_of_H2
    radius hradius coefficient weight regularizer forcing shift hcoefficient hweight hregularizer hforcing
    hshift hsymmetric hpositive hnonzero gradient upperHessian hupperHessian
  let originalSource := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point))
      (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
      (regularizer point) + forcing point
  have hgradientRep (direction : SpatialIndex) :
      (gradient direction : SpatialPoint → ℝ) =ᵐ[volume.restrict upper] solution direction.succ :=
    Filter.EventuallyEq.trans
      (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet hupper inter_subset_left _)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left
        (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
          (ball_subset_ball hradii.le) (solution direction.succ)))
  have hsourceUpper : originalSource =ᵐ[volume.restrict upper]
      (extendL2 hupper upperSource : SpatialPoint → ℝ) := by
    filter_upwards [hsourceRep, Filter.eventually_all.mpr hgradientRep,
      ae_restrict_of_ae (coeFn_extendL2 hupper upperSource), ae_restrict_mem hupper]
      with point hrep hg hextend hp
    rw [hextend, indicator_of_mem hp, hrep]
    have hvector : (WithLp.toLp 2 (fun direction => gradient direction point) : SpatialPoint) =
        WithLp.toLp 2 (fun direction => solution direction.succ point) := by
      apply PiLp.ext
      intro direction
      exact hg direction
    change originalSource point = weight point * RegularizedNorm.metricValue
      (Elliptic.matrixCLM (coefficient point))
      (WithLp.toLp 2 (fun direction => gradient direction point) + shift point)
      (regularizer point) + forcing point
    rw [hvector]
  refine ⟨upperSource, sourceGradient, hsourceGradient, ?_⟩
  have hsourceRestricted : (source : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (ball (0 : SpatialPoint) radius)] signedExtension 0 (-1) originalSource :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le) hsource
  exact Filter.EventuallyEq.trans
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball hradii.le) source)
    (Filter.EventuallyEq.trans hsourceRestricted
      (signedExtension_congr_on_upper_halfBall 0 (-1) radius hsourceUpper))

theorem exists_upper_H3_of_odd_semilinear_solution
    {radius middleRadius sourceRadius outerRadius : ℝ} (hradius : 0 < radius)
    (hinner : radius < middleRadius) (hmiddle : middleRadius < sourceRadius)
    (houter : sourceRadius < outerRadius)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (coefficients : JSPPenrose.BoundaryH3.BoundaryThirdDerivativeCoefficients operator
      (0 : SpatialPoint) radius middleRadius)
    (solution : H1amb (ball (0 : SpatialPoint) outerRadius))
    (source : L2D (ball (0 : SpatialPoint) outerRadius))
    (hsolution : IsLocalWeakSolution operator (ball (0 : SpatialPoint) outerRadius) solution source)
    (coefficient : TensorField) (weight regularizer forcing : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 coefficient (closedUpperHalfSpace 0) point)
    (hweight : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 weight (closedUpperHalfSpace 0) point)
    (hregularizer : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 regularizer (closedUpperHalfSpace 0) point)
    (hforcing : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 forcing (closedUpperHalfSpace 0) point)
    (hshift : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ContDiffWithinAt ℝ 1 shift (closedUpperHalfSpace 0) point)
    (hsymmetric : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      (Elliptic.matrixCLM (coefficient point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric)
    (hpositive : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      ∀ vector : SpatialPoint, vector ≠ 0 → 0 < ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall (0 : SpatialPoint) sourceRadius ∩ closedUpperHalfSpace 0,
      regularizer point ≠ 0)
    (hsource : (source : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball (0 : SpatialPoint) outerRadius)]
      signedExtension 0 (-1) (fun point => weight point *
        RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
          (WithLp.toLp 2 (fun direction => solution direction.succ point) + shift point)
          (regularizer point) + forcing point)) :
    ∃ upperValue : L2D (openUpperHalfBall 0 (0 : SpatialPoint) radius),
      Nonempty (HasIteratedWeakDerivOn (openUpperHalfBall 0 (0 : SpatialPoint) radius) 3 upperValue) ∧
      ((upperValue : SpatialPoint → ℝ) =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)]
        (solution 0 : SpatialPoint → ℝ)) := by
  have hsourcePositive : 0 < sourceRadius := (hradius.trans hinner).trans hmiddle
  obtain ⟨upperSource, sourceGradient, hsourceGradient, hsourceRep⟩ :=
    exists_upper_source_H1_of_odd_semilinear_solution hsourcePositive houter operator hoperator
      solution source hsolution coefficient weight regularizer forcing shift hcoefficient hweight
      hregularizer hforcing hshift hsymmetric hpositive hnonzero hsource
  let restrict := BoundaryHigherRegularity.restrictBall (0 : SpatialPoint) outerRadius sourceRadius
  obtain ⟨_hessian, _hhessian, hrestricted, _hregular⟩ :=
    BoundaryHigherRegularity.exists_inner_ball_H2 operator hoperator (0 : SpatialPoint) houter
      solution source hsolution
  let restricted : H1amb (ball (0 : SpatialPoint) sourceRadius) := WithLp.toLp 2
    (Fin.cons (restrict (solution 0)) (fun direction => restrict (solution direction.succ)))
  obtain ⟨upperValue, hregular, hvalue⟩ := exists_upper_H3_of_odd_solution
    hradius hinner hmiddle operator hoperator htransport hzeroth coefficients
      restricted (restrict source) hrestricted upperSource sourceGradient hsourceGradient hsourceRep
  refine ⟨upperValue, hregular, Filter.EventuallyEq.trans hvalue ?_⟩
  change (restrict (solution 0) : SpatialPoint → ℝ)
    =ᵐ[volume.restrict (openUpperHalfBall 0 (0 : SpatialPoint) radius)] (solution 0 : SpatialPoint → ℝ)
  exact ae_restrict_of_ae_restrict_of_subset
    (inter_subset_left.trans (ball_subset_ball (hinner.trans hmiddle).le))
    (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isOpen_ball.measurableSet
      (ball_subset_ball houter.le) (solution 0))

end

end JSPPenrose.ManifoldMixedGraph.ArtificialDirichlet
