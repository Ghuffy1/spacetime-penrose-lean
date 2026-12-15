import JSPPenrose.SeamJetBasics

/-! Uniform compact margins and the choice of an interior transition interval. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 760000
noncomputable section

namespace JSPPenrose.CollarConstraint
open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace

theorem compact_continuous_value_lower_near
    {P X : Type*} [PseudoMetricSpace P] [TopologicalSpace X] [CompactSpace X]
    (value : P × X → ℝ) (base : P)
    (hcontinuous : ∀ point, ContinuousAt value (base, point))
    (lower : ℝ) (hlower : ∀ point, lower < value (base, point)) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ parameter, dist parameter base < radius →
      ∀ point, lower < value (parameter, point) := by
  have hnear (point : X) : ∀ᶠ pair : P × X in 𝓝 (base, point), lower < value pair :=
    continuousAt_const.eventually_lt (hcontinuous point) (hlower point)
  have huniform : ∀ᶠ parameter : P in 𝓝 base, ∀ point : X, lower < value (parameter, point) := by
    have h := (isCompact_univ : IsCompact (univ : Set X)).eventually_forall_of_forall_eventually
      (x₀ := (base)) (P := fun t x => lower < value (t,x))
      (fun point _ => hnear point)
    exact h.mono fun parameter hparameter point => hparameter point (mem_univ point)
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp huniform
  exact ⟨radius, hradius, fun parameter hparameter => hball hparameter⟩

theorem compact_continuous_positive_margin
    {P X : Type*} [PseudoMetricSpace P] [TopologicalSpace X] [CompactSpace X]
    (value : P × X → ℝ) (base : P)
    (hcontinuous : ∀ point, ContinuousAt value (base, point))
    (hpositive : ∀ point, 0 < value (base, point)) :
    ∃ margin radius : ℝ, 0 < margin ∧ 0 < radius ∧ ∀ parameter,
      dist parameter base < radius → ∀ point, margin ≤ value (parameter, point) := by
  have hbase : Continuous (fun point : X => value (base, point)) := by
    apply continuous_iff_continuousAt.mpr
    intro point
    exact (hcontinuous point).comp (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨lower, hlower, hlowerBound⟩ :=
    (isCompact_univ : IsCompact (univ : Set X)).exists_forall_le'
      hbase.continuousOn (fun point _ => hpositive point)
  obtain ⟨radius, hradius, hnear⟩ := compact_continuous_value_lower_near
    value base hcontinuous (lower / 2)
      (fun point => by linarith only [hlowerBound point (mem_univ point), hlower])
  exact ⟨lower / 2, radius, half_pos hlower, hradius,
    fun parameter hparameter point => (hnear parameter hparameter point).le⟩

theorem compact_continuous_uniform_bound
    {X : Type*} [TopologicalSpace X] {region : Set X} (hcompact : IsCompact region)
    (value : X → ℝ) (hcontinuous : ContinuousOn value region) :
    ∃ bound : ℝ, 0 < bound ∧ ∀ point ∈ region, |value point| ≤ bound := by
  obtain ⟨bound, hbound⟩ := hcompact.bddAbove_image hcontinuous.abs
  refine ⟨|bound| + 1, by positivity, ?_⟩
  intro point hpoint
  have h := hbound (mem_image_of_mem _ hpoint)
  linarith only [h, le_abs_self bound]

theorem gaussian_three_region_positive (gap central trace : ℝ)
    (hgap : 0 < gap) (hcentral : 0 < central) (htrace : 0 < trace) (bound : ℝ) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ scale value weight : ℝ, threshold ≤ scale →
      0 ≤ weight →
      ((gap / 2 ≤ value) ∨ (central ≤ weight ∧ -bound ≤ value)) →
      0 < value + scale * weight * trace / 2 := by
  let threshold := max 1 ((2 * (|bound| + 1)) / (central * trace))
  have hthreshold : 0 < threshold := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨threshold, hthreshold, ?_⟩
  intro scale value weight hscale hweight hcase
  have hscalePositive : 0 < scale := hthreshold.trans_le hscale
  rcases hcase with hendpoint | ⟨hmiddle, hvalue⟩
  · have hterm := mul_nonneg (mul_nonneg hscalePositive.le hweight) htrace.le
    linarith only [hendpoint, hgap, hterm]
  · have hscaleLower : 2 * (|bound| + 1) ≤ scale * (central * trace) :=
      (div_le_iff₀ (mul_pos hcentral htrace)).mp ((le_max_right _ _).trans hscale)
    have hproduct : scale * (central * trace) ≤ scale * (weight * trace) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmiddle htrace.le) hscalePositive.le
    nlinarith only [hvalue, hscaleLower, hproduct, le_abs_self bound]

theorem exists_gaussian_endpoint_transition (radius : ℝ) (hradius : 0 < radius) :
    ∃ left right : ℝ, 1 / 2 < left ∧ left < right ∧ right < 1 ∧
      (∀ time, time ≤ left → |deriv gaussianSmoothingCutoff time - 1| < radius) ∧
      (∀ time, right ≤ time → |deriv gaussianSmoothingCutoff time| < radius) := by
  have hleftContinuous : ContinuousAt gaussianCutoffWeight (1 / 2 : ℝ) :=
    gaussianCutoffWeight_smooth.continuous.continuousAt
  have hrightContinuous : ContinuousAt gaussianCutoffWeight (1 : ℝ) :=
    gaussianCutoffWeight_smooth.continuous.continuousAt
  obtain ⟨leftRadius, hleftRadius, hleftNear⟩ :=
    Metric.continuousAt_iff.mp hleftContinuous radius hradius
  obtain ⟨rightRadius, hrightRadius, hrightNear⟩ :=
    Metric.continuousAt_iff.mp hrightContinuous radius hradius
  let left := 1 / 2 + min leftRadius (1 / 8) / 2
  let right := 1 - min rightRadius (1 / 8) / 2
  have hleftMin : 0 < min leftRadius (1 / 8) := lt_min hleftRadius (by norm_num)
  have hrightMin : 0 < min rightRadius (1 / 8) := lt_min hrightRadius (by norm_num)
  have hleftSmall : dist left (1 / 2) < leftRadius := by
    rw [Real.dist_eq]
    have hdiff : left - 1 / 2 = min leftRadius (1 / 8) / 2 := by dsimp only [left]; ring
    rw [hdiff, abs_of_pos (half_pos hleftMin)]
    linarith only [min_le_left leftRadius (1 / 8), hleftRadius]
  have hrightSmall : dist right 1 < rightRadius := by
    rw [Real.dist_eq]
    have hdiff : right - 1 = -(min rightRadius (1 / 8) / 2) := by dsimp only [right]; ring
    rw [hdiff, abs_neg, abs_of_pos (half_pos hrightMin)]
    linarith only [min_le_left rightRadius (1 / 8), hrightRadius]
  have hleftClose : |gaussianCutoffWeight left - 1| < radius := by
    simpa only [Real.dist_eq, gaussianCutoffWeight_eq_one (time := (1 / 2 : ℝ)) le_rfl]
      using hleftNear hleftSmall
  have hrightClose : |gaussianCutoffWeight right| < radius := by
    simpa only [Real.dist_eq, gaussianCutoffWeight_eq_zero (time := (1 : ℝ)) le_rfl, sub_zero]
      using hrightNear hrightSmall
  refine ⟨left, right, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [left]
    linarith only [hleftMin]
  · dsimp only [left, right]
    linarith only [min_le_right leftRadius (1 / 8), min_le_right rightRadius (1 / 8)]
  · dsimp only [right]
    linarith only [hrightMin]
  · intro time htime
    rw [gaussianSmoothingCutoff_deriv, abs_of_nonpos (by linarith only [(gaussianCutoffWeight_range time).2])]
    have hmono := gaussianCutoffWeight_antitone htime
    have hleftBound := (abs_lt.mp hleftClose).1
    linarith only [hmono, hleftBound]
  · intro time htime
    rw [gaussianSmoothingCutoff_deriv, abs_of_nonneg (gaussianCutoffWeight_range time).1]
    exact (gaussianCutoffWeight_antitone htime).trans_lt
      (by simpa only [abs_of_nonneg (gaussianCutoffWeight_range right).1] using hrightClose)

end JSPPenrose.CollarConstraint

namespace JSPPenrose.CollarCoordinates
open Filter Matrix Metric Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise RealInnerProductSpace

theorem gaussian_compact_positive_margin
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (value : ℝ × X → ℝ) (hcontinuous : Continuous value)
    (hpositive : ∀ point, 0 < value (0, point)) :
    ∃ margin radius : ℝ, 0 < margin ∧ 0 < radius ∧ ∀ parameter,
      |parameter| < radius → ∀ point, margin ≤ value (parameter, point) := by
  obtain ⟨lower, hlower, hlowerBound⟩ :=
    (isCompact_univ : IsCompact (univ : Set X)).exists_forall_le'
      (hcontinuous.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun point _ => hpositive point)
  have hnear (point : X) : ∀ᶠ pair : ℝ × X in 𝓝 (0, point), lower / 2 < value pair :=
    continuousAt_const.eventually_lt hcontinuous.continuousAt
      ((half_lt_self hlower).trans_le (hlowerBound point (mem_univ point)))
  have huniform : ∀ᶠ parameter : ℝ in 𝓝 0, ∀ point : X, lower / 2 < value (parameter, point) := by
    have h := (isCompact_univ : IsCompact (univ : Set X)).eventually_forall_of_forall_eventually
      (x₀ := (0 : ℝ)) (P := fun t x => lower / 2 < value (t,x))
      (fun point _ => hnear point)
    exact h.mono fun parameter hparameter point => hparameter point (mem_univ point)
  obtain ⟨radius, hradius, hball⟩ := Metric.mem_nhds_iff.mp huniform
  refine ⟨lower / 2, radius, half_pos hlower, hradius, ?_⟩
  intro parameter hparameter point
  exact (hball (by simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    using hparameter) point).le

end JSPPenrose.CollarCoordinates
