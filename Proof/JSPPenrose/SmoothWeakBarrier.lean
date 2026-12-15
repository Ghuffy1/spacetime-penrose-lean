module

public import JSPPenrose.WeakComparisonC1
public import JSPPenrose.EllipticCoordinateOperator
public import EllipticPdes.Regularity.CoeffLipWeakGrad
public import EllipticPdes.Regularity.DifferentiatedWkInfty

/-!
The divergence operator applied to a smooth function with Lipschitz principal
coefficients gives an L2 source. Its first coefficient derivatives are the
actual bounded weak derivatives selected by Rademacher's theorem. This gives
the weak equation required for exponential-barrier comparison.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open EllipticPdes.Extension

variable {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}

theorem hasWeakDerivOn_of_contDiffOn
    (hregion : IsOpen region) {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hfunction : ContDiffOn ℝ 1 function region) (direction : Fin dimension)
    (hvalue : MemLp function 2 (volume.restrict region))
    (hderivative : MemLp (partialD direction function) 2 (volume.restrict region)) :
    HasWeakDerivOn region direction (hvalue.toLp function)
      (hderivative.toLp (partialD direction function)) := by
  intro test htest hsupport hsubset
  have hidentity := setIntegral_mul_partialD_eq_neg hregion hfunction htest hsupport hsubset direction
  have hleft : (∫ point in region, hvalue.toLp function point * partialD direction test point) =
      ∫ point in region, function point * partialD direction test point := by
    apply integral_congr_ae
    filter_upwards [hvalue.coeFn_toLp] with point hpoint
    rw [hpoint]
  have hright : (∫ point in region,
      hderivative.toLp (partialD direction function) point * test point) =
      ∫ point in region, partialD direction function point * test point := by
    apply integral_congr_ae
    filter_upwards [hderivative.coeFn_toLp] with point hpoint
    rw [hpoint]
  rw [hleft, hright]
  exact hidentity

/-- An actual C2 function and its classical first two derivatives give an
actual weak solution for a Lipschitz divergence operator. -/
theorem exists_smooth_weak_realization
    (hregion : IsOpen region) (operator : FullEllipticOp dimension)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (function : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hfunction : ContDiffOn ℝ 2 function region)
    (hvalue : MemLp function 2 (volume.restrict region))
    (hgradient : ∀ index, MemLp (partialD index function) 2 (volume.restrict region))
    (hhessian : ∀ first second,
      MemLp (partialD first (partialD second function)) 2 (volume.restrict region)) :
    ∃ source : L2D region,
      source =ᵐ[volume.restrict region] (fun point =>
        -(∑ row, ∑ column,
          (coeffDa operator.toEllipticCoeff column row column point * partialD row function point +
            operator.a point row column * partialD column (partialD row function) point)) +
        (∑ row, operator.b point row * partialD row function point) +
        operator.c point * function point) ∧
      IsLocalWeakSolution operator region
        (WithLp.toLp 2 (Fin.cons (hvalue.toLp function)
          (fun index => (hgradient index).toLp (partialD index function)))) source := by
  let gradient (index : Fin dimension) : L2D region :=
    (hgradient index).toLp (partialD index function)
  let hessian (first second : Fin dimension) : L2D region :=
    (hhessian first second).toLp (partialD first (partialD second function))
  let value : H1amb region := WithLp.toLp 2 (Fin.cons (hvalue.toLp function) gradient)
  let derivativeTerm (row column : Fin dimension) : L2D region :=
    mulCoeffL (measurable_coeffDa operator.toEllipticCoeff column row column)
      (Eventually.of_forall fun point => hoperator.abs_da_le column row column point)
      (gradient row) + operator.toEllipticCoeff.actL row column (hessian column row)
  let principalSource : L2D region := ∑ row, ∑ column, derivativeTerm row column
  let transportSource : L2D region := ∑ row, operator.bAct row (gradient row)
  let zerothSource : L2D region := operator.cAct (hvalue.toLp function)
  let source : L2D region := -principalSource + transportSource + zerothSource
  have hgradientWeak : HasWeakGradOn region function (fun index => partialD index function) :=
    fun test htest hsupport hsubset direction =>
      setIntegral_mul_partialD_eq_neg hregion (hfunction.of_le (by norm_num))
        htest hsupport hsubset direction
  have hvalueMembership : value ∈ W12 region :=
    mem_W12_of_hasWeakGradOn hvalue hgradient hgradientWeak
  have hhessianWeak (row column : Fin dimension) :
      HasWeakDerivOn region column (gradient row) (hessian column row) :=
    hasWeakDerivOn_of_contDiffOn hregion
      ((hfunction.fderiv_of_isOpen hregion (by norm_num)).clm_apply contDiffOn_const)
      column (hgradient row) (hhessian column row)
  have hpair (row column : Fin dimension) :
      WeakBddPair column (fun point => operator.a point row column)
        (coeffDa operator.toEllipticCoeff column row column) :=
    ⟨operator.measurable row column, measurable_coeffDa _ _ _ _,
      hoperator.hasWeakPartial column row column, ⟨operator.Λ, operator.bdd row column⟩,
      ⟨hoperator.A1, Eventually.of_forall fun point => hoperator.abs_da_le column row column point⟩⟩
  have hderivativeTerm (row column : Fin dimension) :
      derivativeTerm row column =ᵐ[volume.restrict region] (fun point =>
        coeffDa operator.toEllipticCoeff column row column point * partialD row function point +
          operator.a point row column * partialD column (partialD row function) point) := by
    filter_upwards [Lp.coeFn_add
      (mulCoeffL (measurable_coeffDa operator.toEllipticCoeff column row column)
        (Eventually.of_forall fun point => hoperator.abs_da_le column row column point)
        (gradient row))
      (operator.toEllipticCoeff.actL row column (hessian column row)),
      mulCoeffL_coeFn (measurable_coeffDa operator.toEllipticCoeff column row column)
        (Eventually.of_forall fun point => hoperator.abs_da_le column row column point)
        (gradient row), operator.toEllipticCoeff.actL_coeFn row column (hessian column row),
      (hgradient row).coeFn_toLp, (hhessian column row).coeFn_toLp]
      with point hadd hfirst hsecond hgrad hhess
    dsimp only [derivativeTerm]
    rw [hadd, Pi.add_apply, hfirst, hsecond, hgrad, hhess]
  have hprincipal : principalSource =ᵐ[volume.restrict region] (fun point =>
      ∑ row, ∑ column,
        (coeffDa operator.toEllipticCoeff column row column point * partialD row function point +
          operator.a point row column * partialD column (partialD row function) point)) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun row => ∑ column, derivativeTerm row column),
      ae_all_iff.mpr (fun row => Lp.coeFn_finsetSum Finset.univ (derivativeTerm row)),
      ae_all_iff.mpr (fun row => ae_all_iff.mpr (fun column => hderivativeTerm row column))]
      with point houter hinner hterms
    dsimp only [principalSource]
    rw [houter]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro row _
    rw [hinner row]
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun column _ => hterms row column
  have htransport : transportSource =ᵐ[volume.restrict region]
      (fun point => ∑ row, operator.b point row * partialD row function point) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun row => operator.bAct row (gradient row)),
      ae_all_iff.mpr (fun row =>
        mulCoeffL_coeFn (operator.b_meas row) (ae_restrict_of_ae (operator.b_bdd row)) (gradient row)),
      ae_all_iff.mpr (fun row => (hgradient row).coeFn_toLp)] with point hsum hterms hgrad
    dsimp only [transportSource]
    rw [hsum]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro row _
    dsimp only [FullEllipticOp.bAct]
    rw [hterms row, hgrad row]
  have hsource : source =ᵐ[volume.restrict region] (fun point =>
      -(∑ row, ∑ column,
        (coeffDa operator.toEllipticCoeff column row column point * partialD row function point +
          operator.a point row column * partialD column (partialD row function) point)) +
      (∑ row, operator.b point row * partialD row function point) + operator.c point * function point) := by
    filter_upwards [Lp.coeFn_add (-principalSource + transportSource) zerothSource,
      Lp.coeFn_add (-principalSource) transportSource, Lp.coeFn_neg principalSource,
      hprincipal, htransport,
      mulCoeffL_coeFn operator.c_meas (ae_restrict_of_ae operator.c_bdd) (hvalue.toLp function),
      hvalue.coeFn_toLp] with point houter hinner hneg hprincipal htransport hzeroth hvalue
    dsimp only [source]
    rw [houter, Pi.add_apply, hinner, Pi.add_apply, hneg, Pi.neg_apply,
      hprincipal, htransport]
    dsimp only [zerothSource, FullEllipticOp.cAct]
    rw [hzeroth, hvalue]
  refine ⟨source, hsource, hvalueMembership, fun test htest => ?_⟩
  have hprincipalIdentity (row column : Fin dimension) :
      ⟪operator.toEllipticCoeff.actL row column (gradient row), htest.partialCls column⟫ =
        -⟪derivativeTerm row column, htest.testCls⟫ := by
    rw [operator.toEllipticCoeff.inner_actL_eq, inner_testCls_eq htest]
    have hleft : (∫ point in region,
        operator.a point row column * gradient row point * htest.partialCls column point) =
        ∫ point in region, operator.a point row column * gradient row point * partialD column test point := by
      apply integral_congr_ae
      filter_upwards [htest.coeFn_partialCls column] with point hpoint
      rw [hpoint]
    have hright : (∫ point in region, derivativeTerm row column point * test point) =
        ∫ point in region,
          (coeffDa operator.toEllipticCoeff column row column point * gradient row point +
            operator.a point row column * hessian column row point) * test point := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add
        (mulCoeffL (measurable_coeffDa operator.toEllipticCoeff column row column)
          (Eventually.of_forall fun point => hoperator.abs_da_le column row column point)
          (gradient row)) (operator.toEllipticCoeff.actL row column (hessian column row)),
        mulCoeffL_coeFn (measurable_coeffDa operator.toEllipticCoeff column row column)
          (Eventually.of_forall fun point => hoperator.abs_da_le column row column point)
          (gradient row), operator.toEllipticCoeff.actL_coeFn row column (hessian column row)]
        with point hadd hfirst hsecond
      dsimp only [derivativeTerm]
      rw [hadd, Pi.add_apply, hfirst, hsecond]
    rw [hleft, hright]
    exact (hpair row column).integral_mul_partialD_eq (hhessianWeak row column)
      htest.1 htest.2.1 htest.2.2
  rw [← inner_testCls_eq htest, pairL_apply]
  change (∑ row, ∑ column,
      ⟪operator.toEllipticCoeff.actL row column (gradient row), htest.partialCls column⟫) +
      (∑ row, ⟪operator.bAct row (gradient row), htest.testCls⟫) +
      ⟪zerothSource, htest.testCls⟫ = ⟪source, htest.testCls⟫
  simp only [hprincipalIdentity]
  dsimp only [source, principalSource, transportSource, zerothSource]
  simp only [inner_add_left, inner_neg_left, sum_inner, Finset.sum_neg_distrib]

theorem memLp_two_of_continuousOn_bounded_closure
    (hregion : MeasurableSet region) (hbounded : Bornology.IsBounded region)
    {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hfunction : ContinuousOn function (closure region)) :
    MemLp function 2 (volume.restrict region) := by
  let : IsFiniteMeasure (volume.restrict region) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hbounded.isCompact_closure.measure_lt_top⟩
  obtain ⟨bound, hbound⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn hfunction
  exact MemLp.of_bound ((hfunction.mono subset_closure).aestronglyMeasurable hregion) bound
    ((ae_restrict_mem hregion).mono fun point hpoint => hbound point (subset_closure hpoint))

/-- The endomorphism corresponding to the row-gradient convention of the
weak form has the transpose coefficient matrix. -/
def divergencePrincipal (operator : FullEllipticOp 3) (point : SpatialPoint) :
    SpatialPoint →L[ℝ] SpatialPoint :=
  Elliptic.matrixCLM (Matrix.of (fun row column => operator.a point column row))

/-- The nondivergence drift includes the divergence of the principal matrix. -/
def divergenceDrift (operator : FullEllipticOp 3) (point : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun row => operator.b point row -
    ∑ column, coeffDa operator.toEllipticCoeff column row column point)

theorem divergence_operator_eq
    (operator : FullEllipticOp 3) {function : SpatialPoint → ℝ} {point : SpatialPoint}
    (hfunction : ContDiffAt ℝ 2 function point) :
    Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
        operator.c function point =
      -(∑ row, ∑ column,
        (coeffDa operator.toEllipticCoeff column row column point * partialD row function point +
          operator.a point row column * partialD column (partialD row function) point)) +
        (∑ row, operator.b point row * partialD row function point) +
        operator.c point * function point := by
  have htrace : Elliptic.traceHessian (divergencePrincipal operator point) function point =
      ∑ row, ∑ column, operator.a point row column *
        partialD column (partialD row function) point := by
    rw [divergencePrincipal, Elliptic.traceHessian_matrixCLM, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro row _
    apply Finset.sum_congr rfl
    intro column _
    change operator.a point row column *
        fderiv ℝ (fderiv ℝ function) point (spatialDirection column) (spatialDirection row) = _
    rw [← Elliptic.secondPartial_eq_fderiv_fderiv hfunction]
    rfl
  rw [Elliptic.nondivOperator, htrace, Elliptic.fderiv_eq_sum_partial]
  have hpartial (index : SpatialIndex) :
      partialDerivative index function point = partialD index function point := rfl
  simp only [divergenceDrift, PiLp.toLp_apply, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_add_distrib, hpartial]
  ring

/-- Smooth functions on a bounded domain have a genuine H1 graph and the
L2 source given by the corrected nondivergence formula. -/
theorem exists_smooth_weak_realization_three
    {region : Set SpatialPoint} (hregion : IsOpen region)
    (hbounded : Bornology.IsBounded region) (operator : FullEllipticOp 3)
    (hoperator : IsLipCoeff operator.toEllipticCoeff)
    {function : SpatialPoint → ℝ} (hfunction : ContDiff ℝ (⊤ : ℕ∞) function) :
    ∃ (value : H1amb region) (source : L2D region),
      (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] function ∧
      source =ᵐ[volume.restrict region]
        Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
          operator.c function ∧
      IsLocalWeakSolution operator region value source := by
  have hvalue := memLp_two_of_continuousOn_bounded_closure hregion.measurableSet hbounded
    hfunction.continuous.continuousOn
  have hgradient (index : SpatialIndex) :=
    memLp_two_of_continuousOn_bounded_closure hregion.measurableSet hbounded
      (contDiff_partialD hfunction index).continuous.continuousOn
  have hhessian (first second : SpatialIndex) :=
    memLp_two_of_continuousOn_bounded_closure hregion.measurableSet hbounded
      (contDiff_partialD (contDiff_partialD hfunction second) first).continuous.continuousOn
  obtain ⟨source, hsource, hsolution⟩ := exists_smooth_weak_realization hregion operator hoperator
    function ((hfunction.of_le (by simp)).contDiffOn) hvalue hgradient hhessian
  refine ⟨_, source, ?_, ?_, hsolution⟩
  · change hvalue.toLp function =ᵐ[volume.restrict region] function
    exact hvalue.coeFn_toLp
  · exact hsource.trans (Eventually.of_forall fun point =>
      (divergence_operator_eq operator ((hfunction.of_le (by simp)).contDiffAt (x := point))).symm)

/-- The trace of the transposed principal matrix is the sum of its diagonal. -/
theorem divergencePrincipal_trace (operator : FullEllipticOp 3) (point : SpatialPoint) :
    LinearMap.trace ℝ SpatialPoint (divergencePrincipal operator point : SpatialPoint →ₗ[ℝ] SpatialPoint) =
      ∑ index, operator.a point index index := by
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun SpatialIndex ℝ)]
  apply Finset.sum_congr rfl
  intro index _
  simp [divergencePrincipal, Matrix.of_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, Elliptic.matrixCLM_apply,
    PiLp.single_apply]

/-- Uniform coefficient bounds give the trace, coercivity, drift, and
potential bounds used by the exponential-barrier calculation. -/
theorem divergence_operator_bounds_ae
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff) :
    ∀ᵐ point ∂volume,
      (∀ vector : SpatialPoint,
        operator.lam * ‖vector‖ ^ 2 ≤ ⟪divergencePrincipal operator point vector, vector⟫) ∧
      LinearMap.trace ℝ SpatialPoint
        (divergencePrincipal operator point : SpatialPoint →ₗ[ℝ] SpatialPoint) ≤ 3 * operator.Λ ∧
      ‖divergenceDrift operator point‖ ≤ 3 * (operator.Bsup + 3 * hoperator.A1) ∧
      operator.c point ≤ operator.Csup := by
  filter_upwards [operator.elliptic,
    ae_all_iff.mpr (fun row => ae_all_iff.mpr (fun column => operator.bdd row column)),
    ae_all_iff.mpr (fun row => operator.b_bdd row), operator.c_bdd]
    with point helliptic hentries htransport hpotential
  refine ⟨?_, ?_, ?_, (le_abs_self _).trans hpotential⟩
  · intro vector
    have hnorm : ‖vector‖ ^ 2 = ∑ index, vector index ^ 2 := by
      simp [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rw [hnorm, real_inner_comm]
    change operator.lam * (∑ index, vector index ^ 2) ≤
      ⟪vector, Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)
        (Matrix.of (fun row column => operator.a point column row)) vector⟫
    rw [Matrix.inner_toEuclideanCLM]
    have h := helliptic (fun index => vector index)
    refine h.trans_eq ?_
    change (∑ row, ∑ column, operator.a point row column * vector row * vector column) =
      ∑ column, vector column * ∑ row, operator.a point row column * vector row
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro column _
    apply Finset.sum_congr rfl
    intro row _
    ring
  · rw [divergencePrincipal_trace]
    calc
      (∑ index, operator.a point index index) ≤ ∑ _ : SpatialIndex, operator.Λ := by
        exact Finset.sum_le_sum fun index _ => (le_abs_self _).trans (hentries index index)
      _ = 3 * operator.Λ := by simp
  · have hentry (row : SpatialIndex) :
        |divergenceDrift operator point row| ≤ operator.Bsup + 3 * hoperator.A1 := by
      change |operator.b point row - ∑ column,
        coeffDa operator.toEllipticCoeff column row column point| ≤ _
      calc
        _ ≤ |operator.b point row| + |∑ column,
            coeffDa operator.toEllipticCoeff column row column point| := abs_sub _ _
        _ ≤ operator.Bsup + ∑ column : SpatialIndex,
            |coeffDa operator.toEllipticCoeff column row column point| :=
          add_le_add (htransport row) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ operator.Bsup + ∑ _ : SpatialIndex, hoperator.A1 := by
          gcongr with column
          exact hoperator.abs_da_le column row column point
        _ = operator.Bsup + 3 * hoperator.A1 := by simp
    have hsum : divergenceDrift operator point =
        ∑ row : SpatialIndex, divergenceDrift operator point row • spatialDirection row := by
      ext index
      simp [spatialDirection, Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    calc
      _ ≤ ∑ row : SpatialIndex,
          ‖divergenceDrift operator point row • spatialDirection row‖ := norm_sum_le _ _
      _ = ∑ row : SpatialIndex, |divergenceDrift operator point row| := by
        apply Finset.sum_congr rfl
        intro row _
        simp [spatialDirection, norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ _ : SpatialIndex, (operator.Bsup + 3 * hoperator.A1) :=
        Finset.sum_le_sum fun row _ => hentry row
      _ = 3 * (operator.Bsup + 3 * hoperator.A1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- The large-parameter exponential barrier has nonpositive source almost
everywhere on its annulus, including across a Lipschitz interface. -/
theorem barrier_source_nonpos_ae
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (center : SpatialPoint) {radius parameter : ℝ} (hradius : 0 < radius)
    (hparameter :
      (2 * (3 * operator.Λ) + 3 * (operator.Bsup + 3 * hoperator.A1) * (1 + radius ^ 2) +
          operator.Csup) / (operator.lam * radius ^ 2) + 1 ≤ parameter) :
    ∀ᵐ point ∂volume.restrict (Metric.ball center radius \ Metric.closedBall center (radius / 2)),
      Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
        operator.c (Elliptic.barrier parameter radius center) point ≤ 0 := by
  filter_upwards [ae_restrict_of_ae (divergence_operator_bounds_ae operator hoperator),
    ae_restrict_mem (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall).measurableSet]
    with point hbounds hpoint
  have houter : ‖point - center‖ < radius := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hpoint.1
  have hinner : radius / 2 < ‖point - center‖ := by
    simpa only [Metric.mem_closedBall, not_le, dist_eq_norm] using hpoint.2
  exact Elliptic.nondivOperator_barrier_nonpos operator.lam_pos
    (mul_nonneg (by norm_num) operator.Λ_nonneg)
    (mul_nonneg (by norm_num)
      (add_nonneg operator.Bsup_nonneg (mul_nonneg (by norm_num) hoperator.A1_nonneg)))
    operator.Csup_nonneg (hbounds.1 (point - center)) hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2
    hradius (by nlinarith) (by nlinarith [norm_nonneg (point - center)]) hparameter

/-- The exponential barrier is supplied as an actual weak solution and an
ordered source class on the annulus. -/
theorem exists_barrier_weak_solution
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (center : SpatialPoint) {radius parameter : ℝ} (hradius : 0 < radius)
    (hparameter :
      (2 * (3 * operator.Λ) + 3 * (operator.Bsup + 3 * hoperator.A1) * (1 + radius ^ 2) +
          operator.Csup) / (operator.lam * radius ^ 2) + 1 ≤ parameter) :
    ∃ (value : H1amb (Metric.ball center radius \ Metric.closedBall center (radius / 2)))
      (source : L2D (Metric.ball center radius \ Metric.closedBall center (radius / 2))),
      (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict
        (Metric.ball center radius \ Metric.closedBall center (radius / 2))]
          Elliptic.barrier parameter radius center ∧
      (∀ᵐ point ∂volume.restrict (Metric.ball center radius \ Metric.closedBall center (radius / 2)),
        (source point : ℝ) ≤ 0) ∧
      IsLocalWeakSolution operator
        (Metric.ball center radius \ Metric.closedBall center (radius / 2)) value source := by
  obtain ⟨value, source, hvalue, hsource, hsolution⟩ := exists_smooth_weak_realization_three
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)
    (Metric.isBounded_ball.subset sdiff_subset) operator hoperator
    (Elliptic.contDiff_barrier parameter radius center)
  refine ⟨value, source, hvalue, ?_, hsolution⟩
  filter_upwards [hsource, barrier_source_nonpos_ae operator hoperator center hradius hparameter]
    with point hfirst hsecond
  rwa [hfirst]

end JSPPenrose.WeakComparison
