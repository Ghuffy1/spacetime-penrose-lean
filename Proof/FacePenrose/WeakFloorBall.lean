module

public import JSPPenrose.SmoothWeakBarrier

@[expose] public section

namespace JSPPenrose.WeakComparison

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity EllipticPdes.Embedding

/-- The unit-rate exponential barrier has a uniform upper source bound on a ball. -/
private theorem floor_barrier_source_le
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius) :
    let driftBound := 3 * (operator.Bsup + 3 * hoperator.A1)
    ∀ᵐ point ∂volume.restrict (Metric.ball center radius),
      Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
        operator.c (Elliptic.barrier 1 radius center) point ≤
          2 * (3 * operator.Λ) + 2 * radius * driftBound := by
  let driftBound := 3 * (operator.Bsup + 3 * hoperator.A1)
  have hdriftNonnegative : 0 ≤ driftBound := by
    dsimp [driftBound]
    positivity [operator.Bsup_nonneg, hoperator.A1_nonneg]
  have hboundNonnegative : 0 ≤ 2 * (3 * operator.Λ) + 2 * radius * driftBound := by
    positivity [operator.Λ_nonneg, hradius, hdriftNonnegative]
  filter_upwards [ae_restrict_of_ae (divergence_operator_bounds_ae operator hoperator),
    ae_restrict_mem Metric.isOpen_ball.measurableSet] with point hbounds hpoint
  have hnorm : ‖point - center‖ ≤ radius := by
    exact (by simpa only [Metric.mem_ball, dist_eq_norm] using hpoint : ‖point - center‖ < radius).le
  have hquadratic : 0 ≤ ⟪point - center, divergencePrincipal operator point (point - center)⟫ := by
    rw [real_inner_comm]
    exact (mul_nonneg operator.lam_pos.le (sq_nonneg _)).trans (hbounds.1 (point - center))
  have htransport : -⟪divergenceDrift operator point, point - center⟫ ≤ radius * driftBound := by
    calc
      _ ≤ |⟪divergenceDrift operator point, point - center⟫| := neg_le_abs _
      _ ≤ ‖divergenceDrift operator point‖ * ‖point - center‖ := abs_real_inner_le_norm _ _
      _ ≤ driftBound * radius :=
        mul_le_mul hbounds.2.2.1 hnorm (norm_nonneg _) hdriftNonnegative
      _ = _ := mul_comm _ _
  have hexponential : Elliptic.barrierExp 1 center point ≤ 1 := by
    calc
      _ ≤ Real.exp 0 := by
        change Real.exp (-(1 : ℝ) * ‖point - center‖ ^ 2) ≤ Real.exp 0
        exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖point - center‖])
      _ = 1 := Real.exp_zero
  rw [Elliptic.nondivOperator_barrier, hpotential]
  simp only [zero_mul, add_zero, mul_one, one_pow]
  calc
    _ ≤ Elliptic.barrierExp 1 center point *
        (2 * (3 * operator.Λ) + 2 * radius * driftBound) := by
      apply mul_le_mul_of_nonneg_left _ (Elliptic.barrierExp_pos 1 center point).le
      linarith only [hbounds.2.1, hquadratic, htransport]
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hexponential hboundNonnegative

/-- A positive source for the negative elliptic operator pushes a weak solution
strictly above its constant lower boundary value inside the ball. -/
theorem weak_floor_ball_barrier
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    (center : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    {height : SpatialPoint → ℝ} {floor margin : ℝ} (hmargin : 0 < margin)
    (hcontinuous : ContinuousOn height (Metric.closedBall center radius))
    (hfloor : ∀ point ∈ Metric.sphere center radius, floor ≤ height point)
    {value : H1amb (Metric.ball center radius)} {source : L2D (Metric.ball center radius)}
    (hsolution : IsLocalWeakSolution operator (Metric.ball center radius) value source)
    (hsource : ∀ᵐ point ∂volume.restrict (Metric.ball center radius), margin ≤ (source point : ℝ))
    (hrepresentative : (value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius)] height) :
    ∃ amplitude > (0 : ℝ), ∀ point ∈ Metric.closedBall center radius,
      floor + amplitude * Elliptic.barrier 1 radius center point ≤ height point := by
  let bound := 2 * (3 * operator.Λ) + 2 * radius * (3 * (operator.Bsup + 3 * hoperator.A1))
  have hbound : 0 ≤ bound := by
    dsimp [bound]
    positivity [operator.Λ_nonneg, operator.Bsup_nonneg, hoperator.A1_nonneg, hradius]
  let amplitude := margin / (bound + 1)
  have hamplitude : 0 < amplitude := div_pos hmargin (by linarith)
  have hampBound : amplitude * bound ≤ margin := by
    have heq : amplitude * (bound + 1) = margin := div_mul_cancel₀ _ (by positivity)
    linarith only [heq, hamplitude]
  let comparator := fun point => floor + amplitude * Elliptic.barrier 1 radius center point
  have hcomparator : ContDiff ℝ (⊤ : ℕ∞) comparator :=
    contDiff_const.add (contDiff_const.mul (Elliptic.contDiff_barrier 1 radius center))
  obtain ⟨comparisonValue, comparisonSource, hcomparisonValue, hcomparisonSource, hcomparison⟩ :=
    exists_smooth_weak_realization_three Metric.isOpen_ball Metric.isBounded_ball operator hoperator
      hcomparator
  have hsourceOrder : ∀ᵐ point ∂volume.restrict (Metric.ball center radius),
      (comparisonSource point : ℝ) ≤ source point := by
    filter_upwards [hcomparisonSource,
      floor_barrier_source_le operator hoperator hpotential center hradius, hsource]
      with point hcomparisonPoint hbarrierPoint hsourcePoint
    rw [hcomparisonPoint]
    change Elliptic.nondivOperator (divergencePrincipal operator) (divergenceDrift operator)
      operator.c (fun point => floor + amplitude * Elliptic.barrier 1 radius center point) point ≤
        source point
    rw [Elliptic.nondivOperator_add_smul _ _ _ (contDiffAt_const (c := floor))
      (Elliptic.contDiff_barrier 1 radius center (n := 2)).contDiffAt,
      Elliptic.nondivOperator_const]
    rw [show operator.c point = 0 by rw [hpotential], zero_mul, zero_add]
    exact ((mul_le_mul_of_nonneg_left hbarrierPoint hamplitude.le).trans hampBound).trans hsourcePoint
  have hinterior := continuous_weak_comparison_ball (by norm_num) center hradius
    operator (Eventually.of_forall fun point => by simp [hpotential])
    hcomparison hsolution hsourceOrder hcomparisonValue hrepresentative
    hcomparator.continuous.continuousOn hcontinuous (fun point hpoint => by
      have hzero := Elliptic.barrier_eq_zero 1 (Metric.mem_sphere.mp hpoint)
      simpa only [comparator, hzero, mul_zero, add_zero] using hfloor point hpoint)
  refine ⟨amplitude, hamplitude, fun point hpoint => ?_⟩
  rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hpoint) with hin | heq
  · exact hinterior point (Metric.mem_ball.mpr hin)
  · simpa only [Elliptic.barrier_eq_zero 1 heq, mul_zero, add_zero] using
      hfloor point (Metric.mem_sphere.mpr heq)

/-- A weak floor contact on a tangent sphere is impossible when the height has
zero one-sided derivative on the closed ball. -/
theorem weak_floor_tangent_contact_excluded
    (operator : FullEllipticOp 3) (hoperator : IsLipCoeff operator.toEllipticCoeff)
    (hpotential : operator.c = fun _ => 0)
    (center contact : SpatialPoint) {radius : ℝ} (hradius : 0 < radius)
    (hcontact : dist contact center = radius)
    {height : SpatialPoint → ℝ} {floor margin : ℝ} (hmargin : 0 < margin)
    (hcontinuous : ContinuousOn height (Metric.closedBall center radius))
    (hfloor : ∀ point ∈ Metric.sphere center radius, floor ≤ height point)
    (hcritical : HasFDerivWithinAt height (0 : SpatialPoint →L[ℝ] ℝ)
      (Metric.closedBall center radius) contact)
    {value : H1amb (Metric.ball center radius)} {source : L2D (Metric.ball center radius)}
    (hsolution : IsLocalWeakSolution operator (Metric.ball center radius) value source)
    (hsource : ∀ᵐ point ∂volume.restrict (Metric.ball center radius), margin ≤ (source point : ℝ))
    (hrepresentative : (value 0 : SpatialPoint → ℝ)
      =ᵐ[volume.restrict (Metric.ball center radius)] height) :
    floor < height contact := by
  obtain ⟨amplitude, hamplitude, hbound⟩ := weak_floor_ball_barrier operator hoperator hpotential
    center hradius hmargin hcontinuous hfloor hsolution hsource hrepresentative
  by_contra! hcontactFloor
  have hequal : height contact = floor :=
    le_antisymm hcontactFloor (hfloor contact (Metric.mem_sphere.mpr hcontact))
  let region := Metric.closedBall center radius
  let comparison := fun point => height point - amplitude * Elliptic.barrier 1 radius center point
  have hminimum : IsLocalMinOn comparison region contact := by
    refine (isMinOn_iff.2 fun point hpoint => ?_).isLocalMinOn
    change height contact - amplitude * Elliptic.barrier 1 radius center contact ≤
      height point - amplitude * Elliptic.barrier 1 radius center point
    rw [hequal, Elliptic.barrier_eq_zero 1 hcontact, mul_zero, sub_zero]
    linarith only [hbound point hpoint]
  have hderivative := hcritical.sub
    (((Elliptic.contDiff_barrier 1 radius center (n := 1)).differentiable (by simp)
      contact).hasFDerivAt.const_mul amplitude).hasFDerivWithinAt
  change HasFDerivWithinAt comparison
    (0 - amplitude • fderiv ℝ (Elliptic.barrier 1 radius center) contact) region contact at hderivative
  have htangent : center - contact ∈ posTangentConeAt region contact := by
    apply sub_mem_posTangentConeAt_of_segment_subset
    have hc : contact ∈ region := Metric.mem_closedBall.mpr hcontact.le
    have hy : center ∈ region := Metric.mem_closedBall_self hradius.le
    exact (convex_closedBall center radius).segment_subset hc hy
  have hnonnegative := hminimum.hasFDerivWithinAt_nonneg hderivative htangent
  simp only [sub_apply, zero_apply, smul_apply, smul_eq_mul,
    Elliptic.fderiv_barrier_radial 1 radius hcontact] at hnonnegative
  have hpositive : 0 < amplitude * (2 * (1 : ℝ) * radius ^ 2 *
      Elliptic.barrierExp 1 center contact) := by
    positivity [Elliptic.barrierExp_pos 1 center contact]
  linarith only [hnonnegative, hpositive]

end

end JSPPenrose.WeakComparison
