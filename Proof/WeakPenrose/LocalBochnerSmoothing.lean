module

public import WeakPenrose.CompactC2Approximation
public import JSPPenrose.C1CompactSmoothApproximation
public import JSPPenrose.CoordinateTestLift
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped ContDiff Manifold Topology

/-- A smooth compactly supported cutoff equals one in a neighborhood of
each point of the specified compact set. -/
theorem exists_smooth_cutoff_on_compact
    {compact region : Set SpatialPoint} (hcompact : IsCompact compact) (hregion : IsOpen region)
    (hsubset : compact ⊆ region) :
    ∃ cutoff : SpatialPoint → ℝ, ContDiff ℝ ∞ cutoff ∧ HasCompactSupport cutoff ∧
      tsupport cutoff ⊆ region ∧ ∀ point ∈ compact, cutoff =ᶠ[𝓝 point] fun _ => 1 := by
  obtain ⟨inner, hinner, hinnerNear, hinnerInside⟩ := exists_compact_between hcompact hregion hsubset
  obtain ⟨outer, houter, houterNear, houterInside⟩ :=
    exists_compact_between hinner hregion hinnerInside
  obtain ⟨cutoff, hsmooth, _, hsupport, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) isOpen_interior hinner.isClosed houterNear
  have hclosed : tsupport cutoff ⊆ outer := by
    unfold tsupport
    rw [hsupport]
    exact closure_minimal interior_subset houter.isClosed
  refine ⟨cutoff, hsmooth, houter.of_isClosed_subset isClosed_closure hclosed,
    hclosed.trans houterInside, fun point hp => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hinnerNear hp)] with other hother
  exact (hone other).mp (interior_subset hother)

theorem contDiff_of_contDiffOn_of_tsupport_subset
    {region : Set SpatialPoint} (hregion : IsOpen region) {function : SpatialPoint → ℝ}
    {order : ℕ∞ω} (hfunction : ContDiffOn ℝ order function region)
    (hsupport : tsupport function ⊆ region) :
    ContDiff ℝ order function := by
  apply contDiff_iff_contDiffAt.2
  intro point
  by_cases hp : point ∈ tsupport function
  · exact hfunction.contDiffAt (hregion.mem_nhds (hsupport hp))
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hp)

/-- A compact subset of an open coordinate chart admits a smooth
approximation of its actual second-order scalar jet. The approximant
has compact support inside that chart and can be lifted to the manifold. -/
theorem exists_smooth_local_C2_approximation
    {compact region : Set SpatialPoint} (hcompact : IsCompact compact) (hregion : IsOpen region)
    (hsubset : compact ⊆ region) {function : SpatialPoint → ℝ}
    (hfunction : ContDiffOn ℝ 2 function region) {error : ℝ} (herror : 0 < error) :
    ∃ smooth : SpatialPoint → ℝ, ContDiff ℝ ∞ smooth ∧ HasCompactSupport smooth ∧
      tsupport smooth ⊆ region ∧ ∀ point ∈ compact,
        ‖smooth point - function point‖ < error ∧
        ‖fderiv ℝ smooth point - fderiv ℝ function point‖ < error ∧
        ‖fderiv ℝ (fderiv ℝ smooth) point - fderiv ℝ (fderiv ℝ function) point‖ < error := by
  obtain ⟨cutoff, hcutoff, hcutoffCompact, hcutoffInside, hcutoffOne⟩ :=
    exists_smooth_cutoff_on_compact hcompact hregion hsubset
  let localized := cutoff * function
  have hlocalized : ContDiff ℝ 2 localized :=
    contDiff_of_contDiffOn_of_tsupport_subset hregion
      ((hcutoff.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffOn.mul hfunction)
      (tsupport_mul_subset_left.trans hcutoffInside)
  obtain ⟨raw, hraw, _, hvalue, hfirst, hsecond⟩ :=
    exists_smooth_value_derivative_hessian_approximation hlocalized hcutoffCompact.mul_right herror
  let smooth := cutoff * raw
  refine ⟨smooth, hcutoff.mul hraw, hcutoffCompact.mul_right,
    tsupport_mul_subset_left.trans hcutoffInside, fun point hp => ?_⟩
  have hlocalEq : localized =ᶠ[𝓝 point] function := by
    filter_upwards [hcutoffOne point hp] with other hother
    simp only [localized, Pi.mul_apply, hother, one_mul]
  have hsmoothEq : smooth =ᶠ[𝓝 point] raw := by
    filter_upwards [hcutoffOne point hp] with other hother
    simp only [smooth, Pi.mul_apply, hother, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsmoothEq.eq_of_nhds, ← hlocalEq.eq_of_nhds]
    exact hvalue point
  · rw [hsmoothEq.fderiv_eq, ← hlocalEq.fderiv_eq]
    exact hfirst point
  · rw [(hsmoothEq.fderiv (𝕜 := ℝ)).fderiv_eq, ← (hlocalEq.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact hsecond point

/-- Smooth test approximation with one fixed compact support. The cutoff
is one on the support of the original test. -/
theorem exists_smooth_test_approximation
    {test cutoff : SpatialPoint → ℝ}
    (htest : ContDiff ℝ 1 test) (htestCompact : HasCompactSupport test)
    (hcutoff : ContDiff ℝ ∞ cutoff) (hcutoffCompact : HasCompactSupport cutoff)
    (hcutoffOne : ∀ point ∈ tsupport test, cutoff point = 1)
    {error : ℝ} (herror : 0 < error) :
    ∃ smooth : SpatialPoint → ℝ, ContDiff ℝ ∞ smooth ∧ tsupport smooth ⊆ tsupport cutoff ∧
      (∀ point, ‖smooth point - test point‖ < error) ∧
      ∀ point, ‖fderiv ℝ smooth point - fderiv ℝ test point‖ < error := by
  obtain ⟨valueBound, hvalueBound⟩ := hcutoff.continuous.norm.bddAbove_range_of_hasCompactSupport
    (hcutoffCompact.comp_left norm_zero)
  obtain ⟨derivativeBound, hderivativeBound⟩ :=
    (hcutoff.continuous_fderiv (by simp)).norm.bddAbove_range_of_hasCompactSupport
      ((hcutoffCompact.fderiv ℝ).comp_left norm_zero)
  let bound := max 1 (max valueBound derivativeBound)
  have hbound : 0 < bound := zero_lt_one.trans_le (le_max_left _ _)
  let tolerance := error / (2 * bound + 1)
  have htolerance : 0 < tolerance := div_pos herror (by positivity)
  have hbudget : bound * tolerance + bound * tolerance < error := by
    dsimp only [tolerance]
    rw [← add_mul, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * bound + 1)).mpr
    nlinarith only [herror]
  obtain ⟨raw, hraw, hvalue, hderivative⟩ :=
    exists_smooth_value_derivative_approximation htest htestCompact htolerance
  let smooth := cutoff * raw
  have hlocalize : cutoff * test = test := by
    funext point
    by_cases hp : point ∈ tsupport test
    · simp [hcutoffOne point hp]
    · simp [image_eq_zero_of_notMem_tsupport hp]
  have herrorFunction : smooth - test = cutoff * (raw - test) := by
    rw [mul_sub, hlocalize]
  have hvaluePoint (point : SpatialPoint) : ‖cutoff point‖ ≤ bound :=
    (hvalueBound (mem_range_self point)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hderivativePoint (point : SpatialPoint) : ‖fderiv ℝ cutoff point‖ ≤ bound :=
    (hderivativeBound (mem_range_self point)).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨smooth, hcutoff.mul hraw, tsupport_mul_subset_left, ?_, ?_⟩
  · intro point
    change ‖(smooth - test) point‖ < error
    rw [herrorFunction]
    change ‖cutoff point * (raw point - test point)‖ < error
    rw [norm_mul]
    have h := mul_le_mul (hvaluePoint point) (hvalue point).le (norm_nonneg _) hbound.le
    linarith only [h, hbudget, mul_nonneg hbound.le htolerance.le]
  · intro point
    have hcutoffDiff := hcutoff.differentiable (by simp) point
    have hrawDiff := hraw.differentiable (by simp) point
    have htestDiff := htest.differentiable one_ne_zero point
    have hsmoothDiff : DifferentiableAt ℝ smooth point :=
      (hcutoff.mul hraw).differentiable (by simp) point
    rw [← fderiv_sub hsmoothDiff htestDiff,
      herrorFunction, fderiv_mul hcutoffDiff (hrawDiff.sub htestDiff), fderiv_sub hrawDiff htestDiff]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul]
    have hfirst := mul_le_mul (hvaluePoint point) (hderivative point).le (norm_nonneg _) hbound.le
    have hsecond := mul_le_mul (hvalue point).le (hderivativePoint point)
      (norm_nonneg _) htolerance.le
    exact (add_le_add hfirst (by simpa only [Pi.sub_apply, mul_comm] using hsecond)).trans_lt hbudget

namespace SmoothCoordinateChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem coordinateTestLift_contMDiff_of_order (chart : SmoothCoordinateChart M)
    (test : SpatialPoint → ℝ) {order : ℕ∞ω} (htest : ContDiff ℝ order test)
    (hcompact : HasCompactSupport test) (htarget : tsupport test ⊆ chart.chart.target)
    (horder : order ≤ ∞) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) order (chart.coordinateTestLift test) := by
  intro point
  by_cases hp : point ∈ chart.chart.source
  · exact (htest.contMDiff.contMDiffAt.comp point
      ((chart.chart_smooth.contMDiffAt (chart.chart.open_source.mem_nhds hp)).of_le horder)).congr_of_eventuallyEq
        (chart.coordinateTestLift_eventuallyEq test hp)
  · have houtside : point ∉ tsupport (chart.coordinateTestLift test) := by
      intro hpoint
      obtain ⟨coordinate, hcoordinate, rfl⟩ :=
        chart.coordinateTestLift_tsupport_subset test hcompact htarget hpoint
      exact hp (chart.chart.map_target (htarget hcoordinate))
    exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp houtside)

theorem coordinateTestLift_pullback_eventuallyEq (chart : SmoothCoordinateChart M)
    (test : SpatialPoint → ℝ) {point : SpatialPoint} (hpoint : point ∈ chart.chart.target) :
    chart.coordinateTestLift test ∘ chart.chart.symm =ᶠ[𝓝 point] test := by
  filter_upwards [chart.chart.open_target.mem_nhds hpoint] with other hother
  exact chart.coordinateTestLift_pullback test hother

end SmoothCoordinateChart

end

end JSPPenrose
