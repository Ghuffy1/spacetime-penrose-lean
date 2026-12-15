module

public import JSPPenrose.SmoothWeakBarrier

/-!
Hopf's boundary-point argument and the strong maximum principle for C1
representatives of weak solutions. The exponential barrier is realized by
the actual Lipschitz divergence operator before weak comparison is applied.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology NNReal ENNReal RealInnerProductSpace

namespace JSPPenrose.WeakComparison

open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding
open EllipticPdes.Extension

variable {dimension : ℕ}

theorem setIntegral_eq_on_larger_domain
    {inner outer : Set (EuclideanSpace ℝ (Fin dimension))} (hsubset : inner ⊆ outer)
    (integrand : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (hvanish : ∀ point ∉ inner, integrand point = 0) :
    (∫ point in inner, integrand point) = ∫ point in outer, integrand point := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hvanish,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun point houtside => hvanish point (fun hinside => houtside (hsubset hinside)))]

theorem weakGradient_restrict
    {inner outer : Set (EuclideanSpace ℝ (Fin dimension))} (hsubset : inner ⊆ outer)
    {function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hgradient : HasWeakGradOn outer function gradient) :
    HasWeakGradOn inner function gradient := by
  intro test htest hsupport htestInner direction
  have hleft := setIntegral_eq_on_larger_domain hsubset
    (fun point => function point * partialD direction test point) (fun point hpoint => by
      rw [show partialD direction test point = 0 from image_eq_zero_of_notMem_tsupport
        (fun h => hpoint (htestInner (tsupport_partialD_subset direction test h))), mul_zero])
  have hright := setIntegral_eq_on_larger_domain hsubset
    (fun point => gradient direction point * test point) (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htestInner h)), mul_zero])
  rw [hleft, hright]
  exact hgradient test htest hsupport (htestInner.trans hsubset) direction

theorem localWeakSol_restrict
    {inner outer : Set (EuclideanSpace ℝ (Fin dimension))} (hsubset : inner ⊆ outer)
    {operator : FullEllipticOp dimension}
    {source function : EuclideanSpace ℝ (Fin dimension) → ℝ}
    {gradient : Fin dimension → EuclideanSpace ℝ (Fin dimension) → ℝ}
    (hsolution : LocalWeakSol outer operator.a operator.b operator.c source function gradient) :
    LocalWeakSol inner operator.a operator.b operator.c source function gradient := by
  intro test htest hsupport htestInner
  have hplain (weight : EuclideanSpace ℝ (Fin dimension) → ℝ) :
      (∫ point in inner, weight point * test point) =
        ∫ point in outer, weight point * test point :=
    setIntegral_eq_on_larger_domain hsubset _ (fun point hpoint => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hpoint (htestInner h)), mul_zero])
  have hderivative (weight : EuclideanSpace ℝ (Fin dimension) → ℝ) (direction : Fin dimension) :
      (∫ point in inner, weight point * partialD direction test point) =
        ∫ point in outer, weight point * partialD direction test point :=
    setIntegral_eq_on_larger_domain hsubset _ (fun point hpoint => by
      rw [show partialD direction test point = 0 from image_eq_zero_of_notMem_tsupport
        (fun h => hpoint (htestInner (tsupport_partialD_subset direction test h))), mul_zero])
  simp_rw [hderivative, hplain]
  exact hsolution test htest hsupport (htestInner.trans hsubset)

/-- A weak solution restricts to a subdomain with its actual value and
source representatives. -/
theorem exists_restricted_weak_solution
    {inner outer : Set (EuclideanSpace ℝ (Fin dimension))} (hsubset : inner ⊆ outer)
    {operator : FullEllipticOp dimension}
    {value : H1amb outer} {source : L2D outer}
    (hsolution : IsLocalWeakSolution operator outer value source) :
    ∃ (restrictedValue : H1amb inner) (restrictedSource : L2D inner),
      (restrictedValue 0 : EuclideanSpace ℝ (Fin dimension) → ℝ)
        =ᵐ[volume.restrict inner] (value 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) ∧
      restrictedSource =ᵐ[volume.restrict inner] source ∧
      IsLocalWeakSolution operator inner restrictedValue restrictedSource := by
  have hmeasure : volume.restrict inner ≤ volume.restrict outer :=
    Measure.restrict_mono hsubset le_rfl
  have hvalue := (Lp.memLp (value 0)).mono_measure hmeasure
  have hgradient (index : Fin dimension) := (Lp.memLp (value index.succ)).mono_measure hmeasure
  have hsource := (Lp.memLp source).mono_measure hmeasure
  have hweak := weakGradient_restrict hsubset (hasWeakGradOn_of_mem_W12 hsolution.1)
  have hplain := (isLocalWeakSolution_iff_localWeakSol operator hsolution.1
    (u := (value 0 : EuclideanSpace ℝ (Fin dimension) → ℝ))
    (G := fun index => (value index.succ : EuclideanSpace ℝ (Fin dimension) → ℝ))
    (f := (source : EuclideanSpace ℝ (Fin dimension) → ℝ))
    EventuallyEq.rfl (fun _ => EventuallyEq.rfl) EventuallyEq.rfl).1 hsolution
  let restrictedValue : H1amb inner :=
    WithLp.toLp 2 (Fin.cons (hvalue.toLp (value 0))
      (fun index => (hgradient index).toLp (value index.succ)))
  refine ⟨restrictedValue, hsource.toLp source, ?_, hsource.coeFn_toLp, ?_⟩
  · change hvalue.toLp (value 0) =ᵐ[volume.restrict inner] value 0
    exact hvalue.coeFn_toLp
  · exact isLocalWeakSolution_of_localWeakSol operator hvalue hgradient hsource hweak
      (localWeakSol_restrict hsubset hplain)

/-- Weak Hopf lemma on an annulus. A strictly smaller value in the ball and
an actual weak subsolution imply a strictly positive outward derivative. -/
theorem weak_hopf_lemma_annulus
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    {center contact : SpatialPoint} {radius : ℝ} (hradius : 0 < radius)
    {function : SpatialPoint → ℝ}
    (hcontinuous : ContinuousOn function (Metric.closedBall center radius))
    (hstrict : ∀ point ∈ Metric.ball center radius, function point < function contact)
    (hcontact : dist contact center = radius) (hdifferentiable : DifferentiableAt ℝ function contact)
    {value : H1amb (Metric.ball center radius \ Metric.closedBall center (radius / 2))}
    {source : L2D (Metric.ball center radius \ Metric.closedBall center (radius / 2))}
    (hsolution : IsLocalWeakSolution operator
      (Metric.ball center radius \ Metric.closedBall center (radius / 2)) value source)
    (hsource : ∀ᵐ point ∂volume.restrict
      (Metric.ball center radius \ Metric.closedBall center (radius / 2)), (source point : ℝ) ≤ 0)
    (hrepresentative : (value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius \ Metric.closedBall center (radius / 2))] function) :
    0 < fderiv ℝ function contact (contact - center) := by
  let parameter : ℝ :=
    (2 * (3 * operator.Λ) + 3 * (operator.Bsup + 3 * hoperator.A1) * (1 + radius ^ 2) +
      operator.Csup) / (operator.lam * radius ^ 2) + 1
  have hparameter : 0 < parameter := by
    dsimp [parameter]
    have := operator.Λ_nonneg
    have := operator.Bsup_nonneg
    have := operator.Csup_nonneg
    have := hoperator.A1_nonneg
    have := operator.lam_pos
    positivity
  obtain ⟨gap, hgap, hgapBound⟩ := exists_gap_on_sphere
    (u := function) (y := center) (x₀ := contact) (s := radius / 2)
    (by linarith) hcontinuous hstrict (NormedSpace.sphere_nonempty.mpr (by positivity))
  let amplitude : ℝ := gap / (2 * Elliptic.barrierMax parameter radius)
  have hamplitude : 0 < amplitude := by
    dsimp [amplitude]
    exact div_pos hgap (mul_pos (by norm_num) (Elliptic.barrierMax_pos hparameter hradius))
  have hamplitudeBound : amplitude * Elliptic.barrierMax parameter radius ≤ gap / 2 := by
    dsimp [amplitude]
    have hnonzero := (Elliptic.barrierMax_pos hparameter hradius).ne'
    field_simp
    exact le_rfl
  let comparator : SpatialPoint → ℝ :=
    fun point => function contact - amplitude * Elliptic.barrier parameter radius center point
  have hcomparatorSmooth : ContDiff ℝ (⊤ : ℕ∞) comparator :=
    contDiff_const.sub (contDiff_const.mul (Elliptic.contDiff_barrier parameter radius center))
  obtain ⟨comparisonValue, comparisonSource, hcomparisonValue, hcomparisonSource, hcomparison⟩ :=
    exists_smooth_weak_realization_three
      (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)
      (Metric.isBounded_ball.subset sdiff_subset) operator hoperator hcomparatorSmooth
  have hbarrier := barrier_source_nonpos_ae operator hoperator center hradius (le_refl parameter)
  have hcomparisonNonnegative : ∀ᵐ point ∂volume.restrict
      (Metric.ball center radius \ Metric.closedBall center (radius / 2)),
      0 ≤ (comparisonSource point : ℝ) := by
    filter_upwards [hcomparisonSource, hbarrier] with point hfirst hsecond
    rw [hfirst]
    change 0 ≤ Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
      operator.c comparator point
    have hformula : Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
        operator.c comparator point = -amplitude *
          Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
            operator.c (Elliptic.barrier parameter radius center) point := by
      have hlinear := Elliptic.nondivOperator_add_smul (divergencePrincipal operator)
        (divergenceDrift operator) operator.c
        (contDiffAt_const (c := function contact))
        (Elliptic.contDiff_barrier parameter radius center (n := 2)).contDiffAt (-amplitude)
        (x := point)
      have hequal : comparator = fun location => function contact +
          (-amplitude) * Elliptic.barrier parameter radius center location := by
        funext location
        dsimp [comparator]
        ring
      rw [hequal, hlinear, Elliptic.nondivOperator_const, hpotential]
      simp
    rw [hformula]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hamplitude.le) hsecond
  have hsourceOrder : ∀ᵐ point ∂volume.restrict
      (Metric.ball center radius \ Metric.closedBall center (radius / 2)),
      (source point : ℝ) ≤ comparisonSource point :=
    (hsource.and hcomparisonNonnegative).mono (fun _ h => h.1.trans h.2)
  have hclosure : closure (Metric.ball center radius \ Metric.closedBall center (radius / 2))
      ⊆ Metric.closedBall center radius :=
    (closure_mono sdiff_subset).trans (closure_ball center hradius.ne').subset
  have hbound := continuous_weak_comparison (by norm_num)
    (Metric.isOpen_ball.sdiff Metric.isClosed_closedBall)
    (Metric.isBounded_ball.subset sdiff_subset) operator
    (Eventually.of_forall fun point => by simp [hpotential])
    hsolution hcomparison hsourceOrder hrepresentative hcomparisonValue
    (hcontinuous.mono hclosure) hcomparatorSmooth.continuous.continuousOn
    (fun point hpoint => by
      have := Elliptic.add_mul_barrier_le_of_mem_frontier hradius hparameter.le hgap.le
        hamplitude.le hamplitudeBound hcontinuous hstrict hgapBound hpoint
      change function point ≤ function contact - amplitude * Elliptic.barrier parameter radius center point
      linarith)
  apply Elliptic.fderiv_pos_of_add_barrier_le hradius hparameter hamplitude hcontact hdifferentiable
  intro point hpoint
  have := hbound point hpoint
  change function point ≤ function contact - amplitude * Elliptic.barrier parameter radius center point at this
  linarith

/-- The weak Hopf lemma on a ball uses its actual weak equation restricted
to the annulus where the barrier has the required sign. -/
theorem weak_hopf_lemma_ball
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    {center contact : SpatialPoint} {radius : ℝ} (hradius : 0 < radius)
    {function : SpatialPoint → ℝ}
    (hcontinuous : ContinuousOn function (Metric.closedBall center radius))
    (hstrict : ∀ point ∈ Metric.ball center radius, function point < function contact)
    (hcontact : dist contact center = radius) (hdifferentiable : DifferentiableAt ℝ function contact)
    {value : H1amb (Metric.ball center radius)} {source : L2D (Metric.ball center radius)}
    (hsolution : IsLocalWeakSolution operator (Metric.ball center radius) value source)
    (hsource : ∀ᵐ point ∂volume.restrict (Metric.ball center radius), (source point : ℝ) ≤ 0)
    (hrepresentative : (value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius)] function) :
    0 < fderiv ℝ function contact (contact - center) := by
  obtain ⟨annularValue, annularSource, hvalue, hannularSource, hannularSolution⟩ :=
    exists_restricted_weak_solution
      (inner := Metric.ball center radius \ Metric.closedBall center (radius / 2))
      sdiff_subset hsolution
  have hsourceNonpos : ∀ᵐ point ∂volume.restrict
      (Metric.ball center radius \ Metric.closedBall center (radius / 2)),
      (annularSource point : ℝ) ≤ 0 := by
    filter_upwards [hannularSource,
      ae_restrict_of_ae_restrict_of_subset sdiff_subset hsource] with point hfirst hsecond
    rwa [hfirst]
  have hvalueRepresentative : (annularValue 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius \ Metric.closedBall center (radius / 2))]
        function := hvalue.trans (ae_restrict_of_ae_restrict_of_subset sdiff_subset hrepresentative)
  exact weak_hopf_lemma_annulus operator hoperator hpotential hradius hcontinuous hstrict
    hcontact hdifferentiable hannularSolution hsourceNonpos hvalueRepresentative

/-- A C1 representative of a weak subsolution with Lipschitz principal
matrix and bounded measurable drift is constant if it reaches its maximum
inside a connected open set. -/
theorem weak_strong_maximum
    {region : Set SpatialPoint} (hregion : IsOpen region) (hconnected : IsPreconnected region)
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    {function : SpatialPoint → ℝ} (hfunction : ContDiffOn ℝ 1 function region)
    {value : H1amb region} {source : L2D region}
    (hsolution : IsLocalWeakSolution operator region value source)
    (hsource : ∀ᵐ point ∂volume.restrict region, (source point : ℝ) ≤ 0)
    (hrepresentative : (value 0 : SpatialPoint → ℝ) =ᵐ[volume.restrict region] function)
    {maximum : SpatialPoint} (hmaximum : maximum ∈ region)
    (hmaximal : ∀ point ∈ region, function point ≤ function maximum) :
    ∀ point ∈ region, function point = function maximum := by
  by_contra hnonconstant
  simp only [not_forall, exists_prop] at hnonconstant
  obtain ⟨other, hother, hotherValue⟩ := hnonconstant
  obtain ⟨center, contact, radius, hradius, hclosedBall, hbelow, hcontactRegion,
      hcontactSphere, hcontactValue⟩ :=
    Elliptic.nondivOperator.exists_ball_below_touching hregion hconnected
      hfunction.continuousOn hmaximum hmaximal hother hotherValue
  have hball : Metric.ball center radius ⊆ region := Metric.ball_subset_closedBall.trans hclosedBall
  obtain ⟨ballValue, ballSource, hvalue, hballSource, hballSolution⟩ :=
    exists_restricted_weak_solution hball hsolution
  have hballSourceNonpos : ∀ᵐ point ∂volume.restrict (Metric.ball center radius),
      (ballSource point : ℝ) ≤ 0 := by
    filter_upwards [hballSource, ae_restrict_of_ae_restrict_of_subset hball hsource]
      with point hfirst hsecond
    rwa [hfirst]
  have hballRepresentative : (ballValue 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius)] function :=
    hvalue.trans (ae_restrict_of_ae_restrict_of_subset hball hrepresentative)
  have hhopf := weak_hopf_lemma_ball operator hoperator hpotential hradius
    (hfunction.continuousOn.mono hclosedBall)
    (fun point hpoint => by rw [hcontactValue]; exact hbelow point hpoint)
    hcontactSphere ((hfunction.contDiffAt (hregion.mem_nhds hcontactRegion)).differentiableAt (by simp))
    hballSolution hballSourceNonpos hballRepresentative
  have hlocalMaximum : IsLocalMax function contact :=
    (show IsMaxOn function region contact from fun point hpoint => by
      rw [hcontactValue]
      exact hmaximal point hpoint).isLocalMax (hregion.mem_nhds hcontactRegion)
  rw [hlocalMaximum.fderiv_eq_zero] at hhopf
  simp at hhopf

end JSPPenrose.WeakComparison
