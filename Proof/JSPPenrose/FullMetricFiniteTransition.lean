import JSPPenrose.FullMetricRescaledControl
import Mathlib.Data.Finset.Lattice.Fold

/-!
A finite collection of actual full-metric charts uses one momentum
transition interval and one smoothing scale. The common choices come from
the proved endpoint estimates before any middle-region bound is selected.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 980000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

theorem quantitative_transition_gain (gap central trace : ℝ)
    (hg : 0 < gap) (hc : 0 < central) (ht : 0 < trace) (bound : ℝ) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ scale value weight : ℝ, threshold ≤ scale →
      0 ≤ weight →
      ((gap / 2 ≤ value) ∨ (central ≤ weight ∧ -bound ≤ value)) →
      gap / 4 < value + scale * weight * trace / 2 := by
  obtain ⟨T,hT,h⟩ := CollarConstraint.gaussian_three_region_positive (gap / 2) central trace
    (half_pos hg) hc ht (bound + gap / 4)
  refine ⟨T,hT,?_⟩
  intro scale value weight hs hw hp
  have u := h scale (value - gap / 4) weight hs hw (by
    rcases hp with hv|⟨a,b⟩
    · left; linarith only [hv]
    · exact Or.inr ⟨a,by linarith only [b]⟩)
  linarith only [u]

private theorem transition_case {x l r u δ ρ g a b v c w M : ℝ}
    (hδ : δ ≤ ρ)
    (he : (|u| < ρ → g / 2 < a) ∧ (|u - 1| < ρ → g / 2 < b))
    (hl : x ≤ l → |u - 1| < δ) (hr : r ≤ x → |u| < δ)
    (hjl : x ≤ l → v = b) (hjr : r ≤ x → v = a)
    (hc : x ∈ Icc l r → c ≤ w) (hm : |v| ≤ M) :
    g / 2 ≤ v ∨ (c ≤ w ∧ -M ≤ v) := by
  by_cases h : x ≤ l
  · exact Or.inl ((he.2 ((hl h).trans_le hδ)).le.trans_eq (hjl h).symm)
  by_cases h' : r ≤ x
  · exact Or.inl ((he.1 ((hr h').trans_le hδ)).le.trans_eq (hjr h').symm)
  exact Or.inr ⟨hc ⟨le_of_not_ge h,le_of_not_ge h'⟩,(abs_le.mp hm).1⟩

private theorem finish_transition (g T c B s τ d a v M : ℝ)
    (halg : ∀ scale value weight : ℝ, T ≤ scale → 0 ≤ weight →
      ((g / 2 ≤ value) ∨ (c ≤ weight ∧ -B ≤ value)) →
      g / 4 < value + scale * weight * τ / 2)
    (hs : T ≤ s) (hs' : 0 ≤ s) (hd : 0 ≤ -d) (ht : τ ≤ a)
    (hc : g / 2 ≤ v ∨ (c ≤ -d ∧ -B ≤ v))
    (hm : M = v - (s * d) * a / 2) : g / 4 < M := by
  have h := halg s v (-d) hs hd hc
  have u := mul_le_mul_of_nonneg_left ht (mul_nonneg hs' hd)
  rw [hm]
  linarith only [h,u]

theorem exists_full_finite_transition_strict_dec
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (reference difference joined tensor tensorDifference : ι → TensorField)
    (hreference : ∀ i, ContDiff ℝ ∞ (reference i))
    (hdifference : ∀ i, ContDiff ℝ ∞ (difference i))
    (hjoined : ∀ i, ContDiff ℝ ∞ (joined i))
    (htensor : ∀ i, ContDiff ℝ ∞ (tensor i))
    (htensorDifference : ∀ i, ContDiff ℝ ∞ (tensorDifference i))
    (hequality : ∀ i point, joined i point = reference i point + (point 0) • difference i point)
    (hreferenceSymmetric : ∀ i point, (reference i point).IsSymm)
    (hdifferenceSymmetric : ∀ i point, (difference i point).IsSymm)
    (hjoinedSymmetric : ∀ i point, (joined i point).IsSymm)
    (hreferenceDet : ∀ i point, (reference i point).det ≠ 0)
    (hrow : ∀ i point row, (reference i (leafInclusion 0 point))⁻¹ 0 row = if row = 0 then 1 else 0)
    (hzero : ∀ i point index, tensorDifference i (leafInclusion 0 point) 0 index = 0)
    (points : ι → Set SurfacePoint) (hpoints : ∀ i, IsCompact (points i))
    (hpositive : ∀ i, ∀ point ∈ points i, (reference i (leafInclusion 0 point)).PosDef)
    (htrace : ∀ i, ∀ point ∈ points i,
      0 < fullNormalTrace (reference i (leafInclusion 0 point)) (difference i (leafInclusion 0 point)))
    (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i)
    (hreferenceMargin : ∀ i, ∀ point ∈ points i,
      gap i ≤ energyDensity (reference i) (fullInverseTraceReversal (reference i) (tensor i))
        (leafInclusion 0 point) - Real.sqrt (momentumNormSq (reference i)
          (fullInverseTraceReversal (reference i) (tensor i)) (leafInclusion 0 point)))
    (hjoinedMargin : ∀ i, ∀ point ∈ points i,
      gap i ≤ energyDensity (joined i)
        (fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other))
        (leafInclusion 0 point) - Real.sqrt (momentumNormSq (joined i)
          (fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other))
          (leafInclusion 0 point))) :
    ∃ left right threshold : ℝ, 1 / 2 < left ∧ left < right ∧ right < 1 ∧ 0 < threshold ∧
      ∀ i scale, threshold ≤ scale → ∀ time, 0 ≤ time → scale * time ≤ 1 →
      ∀ point ∈ points i,
        (fullSmoothedMetric (reference i) (difference i) scale (leafInclusion time point)).PosDef ∧
        gap i / 4 < energyDensity (fullSmoothedMetric (reference i) (difference i) scale)
          (fullInverseTraceReversal (fullSmoothedMetric (reference i) (difference i) scale)
            (gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale)) (leafInclusion time point) -
        Real.sqrt (momentumNormSq (fullSmoothedMetric (reference i) (difference i) scale)
          (fullInverseTraceReversal (fullSmoothedMetric (reference i) (difference i) scale)
            (gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale)) (leafInclusion time point)) := by
  classical
  choose endpointRadius hendpointRadius hendpoint using fun i =>
    exists_full_endpoint_margin_control (reference i) (difference i) (joined i) (tensor i) (tensorDifference i)
      (hreference i) (hdifference i) (hjoined i) (htensor i) (htensorDifference i)
      (hequality i) (hreferenceSymmetric i) (hjoinedSymmetric i) (points i) (hpoints i)
      (fun point hpoint => (hpositive i point hpoint).det_pos.ne')
      (gap i) (hgap i) (hreferenceMargin i) (hjoinedMargin i)
  let commonRadius := Finset.univ.inf' Finset.univ_nonempty endpointRadius
  have hcommonRadius : 0 < commonRadius :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hendpointRadius i)
  have hcommonLe (i : ι) : commonRadius ≤ endpointRadius i :=
    Finset.inf'_le endpointRadius (Finset.mem_univ i)
  obtain ⟨left, right, hleft, horder, hright, hleftCutoff, hrightCutoff⟩ :=
    CollarConstraint.exists_gaussian_endpoint_transition commonRadius hcommonRadius
  have hlocalThreshold (i : ι) : ∃ threshold : ℝ, 0 < threshold ∧
      ∀ scale, threshold ≤ scale → ∀ time, 0 ≤ time → scale * time ≤ 1 →
      ∀ point ∈ points i,
        (fullSmoothedMetric (reference i) (difference i) scale (leafInclusion time point)).PosDef ∧
        gap i / 4 < energyDensity (fullSmoothedMetric (reference i) (difference i) scale)
          (fullInverseTraceReversal (fullSmoothedMetric (reference i) (difference i) scale)
            (gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale)) (leafInclusion time point) -
        Real.sqrt (momentumNormSq (fullSmoothedMetric (reference i) (difference i) scale)
          (fullInverseTraceReversal (fullSmoothedMetric (reference i) (difference i) scale)
            (gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale)) (leafInclusion time point)) := by
    obtain ⟨radius, trace, bound, hradius, htracePositive, hbound, hcontrol⟩ :=
      exists_full_rescaled_control (reference i) (difference i) (tensor i) (tensorDifference i)
        (hreference i) (hdifference i) (htensor i) (htensorDifference i) (hreferenceDet i)
        (fun point first second => (hreferenceSymmetric i point).apply second first)
        (fun point first second => (hdifferenceSymmetric i point).apply second first)
        (points i) (hpoints i) (hpositive i) (htrace i) left right
    obtain ⟨central, hcentral, hconcavity⟩ :=
      CollarConstraint.gaussianSmoothingCutoff_uniform_strict_concavity hleft hright
    obtain ⟨algebraThreshold, halgebraThreshold, halgebra⟩ :=
      quantitative_transition_gain (gap i) central trace (hgap i) hcentral htracePositive bound
    let threshold := max algebraThreshold (max radius⁻¹ (2 / commonRadius))
    have hthreshold : 0 < threshold := halgebraThreshold.trans_le (le_max_left _ _)
    refine ⟨threshold, hthreshold, ?_⟩
    intro scale hscale time htime htimeUpper point hpoint
    have hscalePositive : 0 < scale := hthreshold.trans_le hscale
    have hsmall : |scale⁻¹| ≤ radius := by
      rw [abs_of_pos (inv_pos.mpr hscalePositive)]
      exact (inv_le_comm₀ hscalePositive hradius).mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans hscale))
    have hproduct : 2 ≤ scale * commonRadius :=
      (div_le_iff₀ hcommonRadius).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hscale))
    have hsmallCommon : |scale⁻¹| < commonRadius := by
      rw [abs_of_pos (inv_pos.mpr hscalePositive)]
      apply (inv_lt_comm₀ hscalePositive hcommonRadius).mpr
      have hbound : 1 / commonRadius < scale := (div_lt_iff₀ hcommonRadius).mpr (by linarith only [hproduct])
      simpa only [one_div] using hbound
    have hsmallEndpoint : |scale⁻¹| < endpointRadius i := hsmallCommon.trans_le (hcommonLe i)
    have hrescaledTime : scale * time ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hscalePositive.le htime, htimeUpper⟩
    have hcutoff : deriv CollarConstraint.gaussianSmoothingCutoff (scale * time) ∈ Icc (0 : ℝ) 1 := by
      rw [CollarConstraint.gaussianSmoothingCutoff_deriv]
      exact CollarConstraint.gaussianCutoffWeight_range _
    have hmetricControl := hcontrol scale⁻¹ (scale * time)
      (deriv CollarConstraint.gaussianSmoothingCutoff (scale * time)) hsmall hrescaledTime hcutoff point hpoint
    obtain ⟨hmetricValue, _, _⟩ := fullRescaledMetricJets_actual (reference i) (difference i)
      (hreference i) (hdifference i) scale hscalePositive.ne' time point
    have htimeExact : scale⁻¹ * (scale * time) = time := by
      rw [← mul_assoc, inv_mul_cancel₀ hscalePositive.ne', one_mul]
    have hmetricPositive : (fullSmoothedMetric (reference i) (difference i) scale (leafInclusion time point)).PosDef := by
      rw [← hmetricValue]
      exact hmetricControl.1
    have htraceActual : trace ≤ fullNormalTrace
        (fullSmoothedMetric (reference i) (difference i) scale (leafInclusion time point))
        (difference i (leafInclusion time point)) := by
      rw [← hmetricValue]
      simpa only [htimeExact] using hmetricControl.2.1
    let value := fullRescaledRegularMargin (reference i) (difference i) (tensor i) (tensorDifference i) left right
      (scale⁻¹, scale * time, deriv CollarConstraint.gaussianSmoothingCutoff (scale * time), point)
    let weight := -deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * time)
    have hweight : 0 ≤ weight := neg_nonneg.mpr (CollarConstraint.gaussianSmoothingCutoff_concavity _)
    have hcase : gap i / 2 ≤ value ∨ (central ≤ weight ∧ -bound ≤ value) :=
      transition_case (x := scale * time) (l := left) (r := right)
        (u := deriv CollarConstraint.gaussianSmoothingCutoff (scale * time)) (hcommonLe i)
        (hendpoint i scale⁻¹ (scale * time) (deriv CollarConstraint.gaussianSmoothingCutoff (scale * time))
          hsmallEndpoint hrescaledTime point hpoint)
        (hleftCutoff _) (hrightCutoff _)
        (fullRescaledRegularMargin_joined_region (reference i) (difference i) (tensor i)
          (tensorDifference i) (htensor i) (htensorDifference i) left right scale⁻¹ (scale * time)
          (deriv CollarConstraint.gaussianSmoothingCutoff (scale * time)) point horder)
        (fullRescaledRegularMargin_reference_region (reference i) (difference i) (tensor i) (tensorDifference i)
          left right scale⁻¹ (scale * time) (deriv CollarConstraint.gaussianSmoothingCutoff (scale * time))
          point horder)
        (hconcavity _) hmetricControl.2.2
    exact ⟨hmetricPositive,
      finish_transition (gap i) algebraThreshold central bound scale trace
        (deriv (deriv CollarConstraint.gaussianSmoothingCutoff) (scale * time)) _ value _
        halgebra ((le_max_left _ _).trans hscale) hscalePositive.le hweight htraceActual hcase
        (fullRescaledRegularMargin_actual_constraints (reference i) (difference i)
          (tensor i) (tensorDifference i) (hreference i) (hdifference i) (htensor i) (htensorDifference i)
          (hreferenceSymmetric i) (hdifferenceSymmetric i) (hreferenceDet i) (hrow i) (hzero i)
          left right scale time hscalePositive.ne' point hmetricPositive.det_pos.ne')⟩
  choose threshold hthreshold hlocal using hlocalThreshold
  let commonThreshold := Finset.univ.sup' Finset.univ_nonempty threshold
  have hcommonThreshold : 0 < commonThreshold :=
    (hthreshold (Classical.arbitrary ι)).trans_le (Finset.le_sup' threshold (Finset.mem_univ _))
  refine ⟨left, right, commonThreshold, hleft, horder, hright, hcommonThreshold, ?_⟩
  intro i scale hscale
  exact hlocal i scale ((Finset.le_sup' threshold (Finset.mem_univ i)).trans hscale)

end

end JSPPenrose.CollarCoordinates
