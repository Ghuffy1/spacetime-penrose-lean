module

public import JSPPenrose.InteriorShiftedSource
public import JSPPenrose.HigherInteriorEmbedding
public import JSPPenrose.InteriorC1ToC2
public import EllipticPdes.Regularity.Local.HigherInterior

/-!
A C2 solution of the regularized semilinear equation is smooth in the
interior. The source first has H1 by classical differentiation. The
interior linear gain gives H3. Nonlinear Sobolev algebra then supplies
each next source order from the preceding solution order.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.InteriorSobolevAlgebra

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Topology ContDiff NNReal ENNReal RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open JSPPenrose.WeakRegularizedSource

theorem metric_source_contDiffAt_one
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint) (point : SpatialPoint)
    (hcoefficient : ContDiffAt ℝ 1 coefficient point)
    (hweight : ContDiffAt ℝ 1 weight point)
    (hregularizer : ContDiffAt ℝ 1 regularizer point)
    (hforcing : ContDiffAt ℝ 1 forcing point)
    (hshift : ContDiffAt ℝ 1 shift point)
    (hfunction : ContDiffAt ℝ 2 function point)
    (hpositive : ∀ vector : SpatialPoint, 0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : regularizer point ≠ 0) :
    ContDiffAt ℝ 1
      (fun other => weight other * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient other))
        (WithLp.toLp 2 (fun index => partialD index function other) + shift other)
        (regularizer other) + forcing other) point := by
  have hgradient : ContDiffAt ℝ 1
      (fun other => (WithLp.toLp 2 (fun index => partialD index function other) : SpatialPoint)) point :=
    (contDiffAt_piLp 2).mpr (fun index =>
      ((hfunction.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const))
  have hvector := hgradient.add hshift
  have hmatrix : ContDiffAt ℝ 1 (fun other => Elliptic.matrixCLM (coefficient other)) point :=
    RegularizedNorm.matrixOperatorMap.contDiff.contDiffAt.comp point hcoefficient
  have hradicand := ((hmatrix.clm_apply hvector).inner ℝ hvector).add (hregularizer.pow 2)
  have hradicandNonzero :
      ⟪Elliptic.matrixCLM (coefficient point)
          (WithLp.toLp 2 (fun index => partialD index function point) + shift point),
        WithLp.toLp 2 (fun index => partialD index function point) + shift point⟫ + regularizer point ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (hpositive _) (sq_pos_of_ne_zero hnonzero)).ne'
  exact (hweight.mul (hradicand.sqrt hradicandNonzero)).add hforcing

theorem interior_gain_from_source_family
    (order : ℕ) (operator : FullEllipticOp 3)
    (hprincipal : IsCkCoeff operator.toEllipticCoeff (order + 1))
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius sourceRadius : ℝ} (hradii : radius < sourceRadius)
    (function source : SpatialPoint → ℝ)
    (hfunction : ∀ point ∈ closedBall base sourceRadius, ContDiffAt ℝ 1 function point)
    (hsource : MemLp source 2 (volume.restrict (ball base sourceRadius)))
    (sourceFamily : HasIteratedWeakDerivOn (ball base sourceRadius) order (hsource.toLp source))
    (hsolution : LocalWeakSol (ball base sourceRadius) operator.a operator.b operator.c source function
      (fun index => partialD index function)) :
    ∃ hmem : MemLp function 2 (volume.restrict (ball base radius)),
      Nonempty (HasIteratedWeakDerivOn (ball base radius) (order + 2) (hmem.toLp function)) := by
  have hfunctionMem : MemLp function 2 (volume.restrict (ball base sourceRadius)) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base sourceRadius)
      ball_subset_closedBall (fun point hp => (hfunction point hp).continuousAt.continuousWithinAt) 2
  have hgradientMem (index : SpatialIndex) : MemLp (partialD index function) 2
      (volume.restrict (ball base sourceRadius)) :=
    memLp_of_continuousOn_compact isOpen_ball.measurableSet (isCompact_closedBall base sourceRadius)
      ball_subset_closedBall (fun point hp =>
        (((hfunction point hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt) 2
  let solution : H1amb (ball base sourceRadius) := WithLp.toLp 2
    (Fin.cons (hfunctionMem.toLp function) (fun index => (hgradientMem index).toLp (partialD index function)))
  have hlocal : IsLocalWeakSolution operator (ball base sourceRadius) solution (hsource.toLp source) :=
    isLocalWeakSolution_of_localWeakSol operator hfunctionMem hgradientMem hsource
      (hasWeakGradOn_of_coordinate_contDiffOn isOpen_ball
        (fun point hp => (hfunction point (ball_subset_closedBall hp)).contDiffWithinAt)) hsolution
  obtain ⟨bound, _hbound, hboundFamily⟩ := JSPPenrose.HalfBallHigherEmbedding.exists_iteratedL2Bound sourceFamily
  obtain ⟨_constant, _hconstant, hestimate⟩ := higher_interior_regularity_W12 (n := 2) operator
    isOpen_ball.measurableSet isOpen_ball (hprincipal.toIsC1Coeff (by omega)) order
    hprincipal.toIsWkInftyCoeff (zeroLowerCoefficients operator htransport hzeroth order)
    (isCompact_closedBall base radius) (closedBall_subset_ball hradii)
  obtain ⟨family, _hfamilyBound⟩ := hestimate solution (hsource.toLp source) bound sourceFamily hboundFamily hlocal
  let value := restrictL2 (Ω := ball base radius) (extendL2 isClosed_closedBall.measurableSet
    (restrictL2 (Ω := closedBall base radius) (extendL2 isOpen_ball.measurableSet (solution 0))))
  have hvalue : (value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)] function := by
    have houterRestriction : (value : SpatialPoint → ℝ) =ᵐ[volume.restrict (ball base radius)]
        restrictL2 (Ω := closedBall base radius) (extendL2 isOpen_ball.measurableSet (solution 0)) :=
      coeFn_restrictL2_extendL2_of_subset isClosed_closedBall.measurableSet isOpen_ball.measurableSet
        ball_subset_closedBall _
    have hinnerRestriction :
        (restrictL2 (Ω := closedBall base radius)
          (extendL2 isOpen_ball.measurableSet (solution 0)) : SpatialPoint → ℝ)
          =ᵐ[volume.restrict (ball base radius)] solution 0 :=
      ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
        (coeFn_restrictL2_extendL2_of_subset isOpen_ball.measurableSet isClosed_closedBall.measurableSet
          (closedBall_subset_ball hradii) (solution 0))
    have hsolutionValue : (solution 0 : SpatialPoint → ℝ)
        =ᵐ[volume.restrict (ball base radius)] function :=
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hradii.le) hfunctionMem.coeFn_toLp
    exact Filter.EventuallyEq.trans houterRestriction
      (Filter.EventuallyEq.trans hinnerRestriction hsolutionValue)
  have hmem := (Lp.memLp value).ae_eq hvalue
  have hequal : value = hmem.toLp function := Lp.ext (hvalue.trans hmem.coeFn_toLp.symm)
  exact ⟨hmem, ⟨(family.restrict isClosed_closedBall.measurableSet isOpen_ball.measurableSet
    ball_subset_closedBall).congr hequal⟩⟩

theorem contDiffOn_infty_of_C2_regularized_solution
    (operator : FullEllipticOp 3)
    (hprincipal : ∀ order : ℕ, IsCkCoeff operator.toEllipticCoeff order)
    (htransport : operator.b = fun _ _ => 0) (hzeroth : operator.c = fun _ => 0)
    (base : SpatialPoint) {radius outerRadius : ℝ} (hradius : 0 < radius) (hradii : radius < outerRadius)
    (coefficient : TensorField) (weight regularizer forcing function : SpatialPoint → ℝ)
    (shift : SpatialPoint → SpatialPoint)
    (hcoefficient : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ coefficient point)
    (hweight : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ weight point)
    (hregularizer : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ regularizer point)
    (hforcing : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ forcing point)
    (hshift : ∀ point ∈ closedBall base outerRadius, ContDiffAt ℝ ∞ shift point)
    (hfunction : ContDiffOn ℝ 2 function (ball base outerRadius))
    (hpositive : ∀ point ∈ closedBall base outerRadius, ∀ vector : SpatialPoint,
      0 ≤ ⟪Elliptic.matrixCLM (coefficient point) vector, vector⟫)
    (hnonzero : ∀ point ∈ closedBall base outerRadius, regularizer point ≠ 0)
    (hsolution : LocalWeakSol (ball base outerRadius) operator.a operator.b operator.c
      (fun point => weight point * RegularizedNorm.metricValue (Elliptic.matrixCLM (coefficient point))
        (WithLp.toLp 2 (fun index => partialD index function point) + shift point)
        (regularizer point) + forcing point)
      function (fun index => partialD index function)) :
    ContDiffOn ℝ ∞ function (ball base radius) := by
  let actualSource := fun point => weight point * RegularizedNorm.metricValue
    (Elliptic.matrixCLM (coefficient point))
    (WithLp.toLp 2 (fun index => partialD index function point) + shift point)
    (regularizer point) + forcing point
  have hlocalC2 (inner : ℝ) (hinner : inner < outerRadius) (point : SpatialPoint)
      (hp : point ∈ closedBall base inner) : ContDiffAt ℝ 2 function point :=
    hfunction.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hinner hp))
  have hbase : LocalBallHk base outerRadius 3 function := by
    intro small hsmall hsmallOuter
    let sourceRadius := (small + outerRadius) / 2
    have hsmallSource : small < sourceRadius := by dsimp only [sourceRadius]; linarith
    have hsourceOuter : sourceRadius < outerRadius := by dsimp only [sourceRadius]; linarith
    have hsourceC1 (point : SpatialPoint) (hp : point ∈ closedBall base sourceRadius) :
        ContDiffAt ℝ 1 actualSource point :=
      metric_source_contDiffAt_one coefficient weight regularizer forcing function shift point
        ((hcoefficient point (closedBall_subset_closedBall hsourceOuter.le hp)).of_le (by simp))
        ((hweight point (closedBall_subset_closedBall hsourceOuter.le hp)).of_le (by simp))
        ((hregularizer point (closedBall_subset_closedBall hsourceOuter.le hp)).of_le (by simp))
        ((hforcing point (closedBall_subset_closedBall hsourceOuter.le hp)).of_le (by simp))
        ((hshift point (closedBall_subset_closedBall hsourceOuter.le hp)).of_le (by simp))
        (hlocalC2 sourceRadius hsourceOuter point hp)
        (hpositive point (closedBall_subset_closedBall hsourceOuter.le hp))
        (hnonzero point (closedBall_subset_closedBall hsourceOuter.le hp))
    obtain ⟨hsourceMem, sourceFamily, _hsourceRep⟩ := exists_iteratedWeakDerivatives_of_contDiffAt_ball
      1 base sourceRadius actualSource hsourceC1
    exact interior_gain_from_source_family 1 operator (hprincipal 2) htransport hzeroth base hsmallSource
      function actualSource
      (fun point hp => (hlocalC2 sourceRadius hsourceOuter point hp).of_le (by norm_num))
      hsourceMem sourceFamily (WeakComparison.localWeakSol_restrict (ball_subset_ball hsourceOuter.le) hsolution)
  have hall : ∀ order : ℕ, LocalBallHk base outerRadius (order + 3) function := by
    intro order
    induction order with
    | zero => exact hbase
    | succ order ih =>
      intro small hsmall hsmallOuter
      let dataRadius := (small + outerRadius) / 2
      let sourceRadius := (small + dataRadius) / 2
      have hsmallSource : small < sourceRadius := by dsimp only [sourceRadius, dataRadius]; linarith
      have hsourceData : sourceRadius < dataRadius := by dsimp only [sourceRadius, dataRadius]; linarith
      have hdataOuter : dataRadius < outerRadius := by dsimp only [dataRadius]; linarith
      have hsourceOuter : sourceRadius < outerRadius := hsourceData.trans hdataOuter
      obtain ⟨hmem, ⟨family⟩⟩ := ih dataRadius (hsmall.trans (hsmallSource.trans hsourceData)) hdataOuter
      have hsourceHigher := shifted_metric_source_local_Hk order base dataRadius
        coefficient weight regularizer forcing function shift
        (fun point hp => hcoefficient point (closedBall_subset_closedBall hdataOuter.le hp))
        (fun point hp => hweight point (closedBall_subset_closedBall hdataOuter.le hp))
        (fun point hp => hregularizer point (closedBall_subset_closedBall hdataOuter.le hp))
        (fun point hp => hforcing point (closedBall_subset_closedBall hdataOuter.le hp))
        (fun point hp => hshift point (closedBall_subset_closedBall hdataOuter.le hp))
        (fun point hp => (hlocalC2 dataRadius hdataOuter point hp).of_le (by norm_num))
        hmem (by convert family using 1 <;> omega)
        (fun point hp => hpositive point (closedBall_subset_closedBall hdataOuter.le hp))
        (fun point hp => hnonzero point (closedBall_subset_closedBall hdataOuter.le hp))
      obtain ⟨hsourceMem, ⟨sourceFamily⟩⟩ := hsourceHigher sourceRadius (hsmall.trans hsmallSource) hsourceData
      obtain ⟨hfunctionMem, ⟨higher⟩⟩ := interior_gain_from_source_family (order + 2) operator
        (hprincipal (order + 2 + 1)) htransport hzeroth base hsmallSource function actualSource
        (fun point hp => (hlocalC2 sourceRadius hsourceOuter point hp).of_le (by norm_num))
        hsourceMem sourceFamily (WeakComparison.localWeakSol_restrict (ball_subset_ball hsourceOuter.le) hsolution)
      exact ⟨hfunctionMem, ⟨by convert higher using 1 <;> omega⟩⟩
  apply contDiffOn_infty.mpr
  intro order
  let dataRadius := (radius + outerRadius) / 2
  have hradiusData : radius < dataRadius := by dsimp only [dataRadius]; linarith
  have hdataOuter : dataRadius < outerRadius := by dsimp only [dataRadius]; linarith
  obtain ⟨hmem, ⟨family⟩⟩ := hall order dataRadius (hradius.trans hradiusData) hdataOuter
  exact contDiffOn_of_ball_hasIteratedWeakDerivOn order base hradius hradiusData (hmem.toLp function)
    (family.mono (by omega)) function (hfunction.continuousOn.mono (ball_subset_ball hdataOuter.le)) hmem.coeFn_toLp

end

end JSPPenrose.InteriorSobolevAlgebra
