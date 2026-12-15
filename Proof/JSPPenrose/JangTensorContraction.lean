module

public import JSPPenrose.JangPrincipal
public import JSPPenrose.TangentialTraceOrder

/-!
The graph inverse metric contracts nonnegative quadratic forms to
nonnegative scalars. This proves the Hessian ordering needed for
comparison of the quasilinear regularized Jang equation.
-/

@[expose] public section

namespace JSPPenrose.Jang

noncomputable section

open scoped BigOperators RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

def graphTrace (tensor : V →L[ℝ] V →L[ℝ] ℝ) (gradient : V) : ℝ :=
  MetricContraction.trace tensor - tensor gradient gradient / (graphWeight gradient) ^ 2

theorem graphTrace_nonneg (tensor : V →L[ℝ] V →L[ℝ] ℝ) (gradient : V)
    (hnonnegative : ∀ vector, 0 ≤ tensor vector vector) :
    0 ≤ graphTrace tensor gradient := by
  have htrace : 0 ≤ MetricContraction.trace tensor := by
    rw [MetricContraction.trace_eq_sum tensor (stdOrthonormalBasis ℝ V)]
    exact Finset.sum_nonneg fun index _ => hnonnegative _
  by_cases hzero : gradient = 0
  · simpa only [graphTrace, hzero, map_zero, ContinuousLinearMap.zero_apply,
      zero_div, sub_zero] using htrace
  let magnitude := ‖gradient‖
  let normal := magnitude⁻¹ • gradient
  have hmagnitude : 0 < magnitude := norm_pos_iff.mpr hzero
  have hunit : inner ℝ normal normal = 1 := by
    simp only [normal, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      starRingEnd_apply, star_trivial]
    dsimp only [magnitude]
    field_simp [(norm_pos_iff.mpr hzero).ne']
  have hparallel : gradient = magnitude • normal := by
    dsimp only [normal]
    rw [smul_smul, mul_inv_cancel₀ hmagnitude.ne', one_smul]
  have hplane := MetricContraction.tangentialTensorTrace_le_of_quadratic_le
    (0 : V →L[ℝ] V →L[ℝ] ℝ) tensor normal hunit (fun vector _ => hnonnegative vector)
  have hzeroTrace : MetricContraction.trace (0 : V →L[ℝ] V →L[ℝ] ℝ) = 0 :=
    (MetricContraction.traceMap : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ).map_zero
  have hplaneNonnegative : 0 ≤ MetricContraction.trace tensor - tensor normal normal := by
    simpa only [MetricContraction.tangentialTensorTrace_eq, hzeroTrace,
      ContinuousLinearMap.zero_apply, sub_zero] using hplane
  have hnormalNonnegative := hnonnegative normal
  have hdenominator : 0 < (graphWeight gradient) ^ 2 := pow_pos (graphWeight_pos gradient) 2
  have hpairing : tensor gradient gradient = magnitude ^ 2 * tensor normal normal := by
    conv_lhs => rw [hparallel]
    simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  unfold graphTrace
  rw [hpairing]
  apply (sub_nonneg.mpr)
  apply (div_le_iff₀ hdenominator).mpr
  rw [graphWeight_sq]
  change magnitude ^ 2 * tensor normal normal ≤ MetricContraction.trace tensor * (1 + magnitude ^ 2)
  nlinarith [mul_nonneg (sq_nonneg magnitude) hplaneNonnegative]

theorem graphTrace_sub (first second : V →L[ℝ] V →L[ℝ] ℝ) (gradient : V) :
    graphTrace (first - second) gradient = graphTrace first gradient - graphTrace second gradient := by
  have htrace : MetricContraction.trace (first - second) =
      MetricContraction.trace first - MetricContraction.trace second :=
    (MetricContraction.traceMap : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ).map_sub first second
  simp only [graphTrace, htrace, ContinuousLinearMap.sub_apply]
  ring

theorem graphTrace_mono (first second : V →L[ℝ] V →L[ℝ] ℝ) (gradient : V)
    (hle : ∀ vector, first vector vector ≤ second vector vector) :
    graphTrace first gradient ≤ graphTrace second gradient := by
  have hnonnegative := graphTrace_nonneg (second - first) gradient (fun vector => by
    change 0 ≤ second vector vector - first vector vector
    exact sub_nonneg.mpr (hle vector))
  rw [graphTrace_sub] at hnonnegative
  exact sub_nonneg.mp hnonnegative

end

end JSPPenrose.Jang
