import JSPPenrose.FullMetricFiniteTransition
import JSPPenrose.FullMetricOuterCutoff

/-!
One momentum transition and one scale work for a finite family of full
coordinate collars. A fixed metric cutoff gives exact recovery at both ends.
-/

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 980000

namespace JSPPenrose.CollarCoordinates

noncomputable section

open Filter Matrix Set
open scoped BigOperators ContDiff Topology Matrix.Norms.Elementwise

private theorem transfer_outer_gap {g a b : ℝ} {P Q : CovariantTensor} (hg : 0 < g)
    (h : Q.PosDef ∧ g / 2 < b) (hp : P = Q) (he : P.PosDef → a = b) :
    P.PosDef ∧ g / 4 < a := by
  have hP : P.PosDef := hp.symm ▸ h.1
  exact ⟨hP, (show g / 4 < g / 2 by linarith).trans (h.2.trans_eq (he hP).symm)⟩

theorem exists_full_finite_strict_dec_exact_ends
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (reference difference joined tensor tensorDifference : ι → TensorField)
    (hreference : ∀ i, ContDiff ℝ ∞ (reference i))
    (hdifference : ∀ i, ContDiff ℝ ∞ (difference i))
    (_hjoined : ∀ i, ContDiff ℝ ∞ (joined i))
    (htensor : ∀ i, ContDiff ℝ ∞ (tensor i))
    (htensorDifference : ∀ i, ContDiff ℝ ∞ (tensorDifference i))
    (hequality : ∀ i point, joined i point = reference i point + (point 0) • difference i point)
    (hreferenceSymmetric : ∀ i point, (reference i point).IsSymm)
    (hdifferenceSymmetric : ∀ i point, (difference i point).IsSymm)
    (_hjoinedSymmetric : ∀ i point, (joined i point).IsSymm)
    (hreferenceDet : ∀ i point, (reference i point).det ≠ 0)
    (hrow : ∀ i point row, (reference i (leafInclusion 0 point))⁻¹ 0 row = if row = 0 then 1 else 0)
    (hzero : ∀ i point index, tensorDifference i (leafInclusion 0 point) 0 index = 0)
    (points : ι → Set SurfacePoint) (hpoints : ∀ i, IsCompact (points i))
    (past future : ℝ) (hpast : 0 ≤ past) (hfuture : 0 < future)
    (hreferencePositive : ∀ i, ∀ time ∈ Icc (0 : ℝ) future, ∀ point ∈ points i,
      (reference i (leafInclusion time point)).PosDef)
    (hjoinedPositive : ∀ i, ∀ time ∈ Icc (-past) 0, ∀ point ∈ points i,
      (joined i (leafInclusion time point)).PosDef)
    (htrace : ∀ i, ∀ point ∈ points i,
      0 < fullNormalTrace (reference i (leafInclusion 0 point)) (difference i (leafInclusion 0 point)))
    (gap : ι → ℝ) (hgap : ∀ i, 0 < gap i)
    (hreferenceMargin : ∀ i, ∀ time ∈ Icc (0 : ℝ) future, ∀ point ∈ points i,
      gap i ≤ energyDensity (reference i) (fullInverseTraceReversal (reference i) (tensor i))
        (leafInclusion time point) - Real.sqrt (momentumNormSq (reference i)
          (fullInverseTraceReversal (reference i) (tensor i)) (leafInclusion time point)))
    (hjoinedMargin : ∀ i, ∀ time ∈ Icc (-past) 0, ∀ point ∈ points i,
      gap i ≤ energyDensity (joined i)
        (fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other))
        (leafInclusion time point) - Real.sqrt (momentumNormSq (joined i)
          (fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other))
          (leafInclusion time point))) :
    ∃ left right threshold : ℝ, 1 / 2 < left ∧ left < right ∧ right < 1 ∧ 0 < threshold ∧
      ∀ i scale, threshold ≤ scale →
      let leaf := fullSmoothedMetric (reference i)
        (fullCutoffDifference (difference i) (future / 3) (2 * future / 3)) scale
      let momentum := gaussianSmoothedMomentum (tensor i) (tensorDifference i) left right scale
      let actual := fullInverseTraceReversal leaf momentum
      (∀ time ∈ Icc (-past) future, ∀ point ∈ points i,
        (leaf (leafInclusion time point)).PosDef ∧
        gap i / 4 < energyDensity leaf actual (leafInclusion time point) -
          Real.sqrt (momentumNormSq leaf actual (leafInclusion time point))) ∧
      (∀ point, leaf =ᶠ[𝓝 (leafInclusion (-past) point)] joined i ∧
        actual =ᶠ[𝓝 (leafInclusion (-past) point)]
          fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other)) ∧
      ∀ point, leaf =ᶠ[𝓝 (leafInclusion future point)] reference i ∧
        actual =ᶠ[𝓝 (leafInclusion future point)] fullInverseTraceReversal (reference i) (tensor i) := by
  classical
  let cutLeft := future / 3
  let cutRight := 2 * future / 3
  have hcutLeft : 0 < cutLeft := div_pos hfuture (by norm_num)
  have hcutOrder : cutLeft < cutRight := by dsimp only [cutLeft, cutRight]; linarith
  let differenceCut := fun i => fullCutoffDifference (difference i) cutLeft cutRight
  let joinedCut := fun i => fullCutoffJoined (reference i) (difference i) cutLeft cutRight
  have hdifferenceCut (i) : ContDiff ℝ ∞ (differenceCut i) :=
    fullCutoffDifference_contDiff (difference i) (hdifference i) cutLeft cutRight
  have hjoinedCut (i) : ContDiff ℝ ∞ (joinedCut i) :=
    fullCutoffJoined_contDiff (reference i) (difference i) (hreference i) (hdifference i) cutLeft cutRight
  have hdifferenceCutSymmetric (i point) : (differenceCut i point).IsSymm :=
    Matrix.IsSymm.ext (fun row column => fullCutoffDifference_symmetric (difference i)
      (fun other first second => (hdifferenceSymmetric i other).apply second first)
      cutLeft cutRight point column row)
  have hjoinedCutSymmetric (i point) : (joinedCut i point).IsSymm :=
    Matrix.IsSymm.ext (fun row column => fullCutoffJoined_symmetric (reference i) (difference i)
      (fun other first second => (hreferenceSymmetric i other).apply second first)
      (fun other first second => (hdifferenceSymmetric i other).apply second first)
      cutLeft cutRight point column row)
  have hnegative (i) (point : SpatialPoint) (htime : point 0 ≤ 0) :
      joinedCut i =ᶠ[𝓝 point] joined i :=
    fullCutoffJoined_germ (reference i) (difference i) (joined i) (hequality i)
      cutLeft cutRight hcutLeft hcutOrder point htime
  have hnegativeTensor (i) (point : SpatialPoint) (htime : point 0 ≤ 0) :
      fullInverseTraceReversal (joinedCut i) (fun other => tensor i other + tensorDifference i other) =ᶠ[𝓝 point]
        fullInverseTraceReversal (joined i) (fun other => tensor i other + tensorDifference i other) :=
    fullInverseTraceReversal_congr (hnegative i point htime) Filter.EventuallyEq.rfl
  have hjoinedCutMargin (i time) (htime : time ∈ Icc (-past) 0) (point) (hpoint : point ∈ points i) :
      gap i ≤ energyDensity (joinedCut i)
        (fullInverseTraceReversal (joinedCut i) (fun other => tensor i other + tensorDifference i other))
        (leafInclusion time point) - Real.sqrt (momentumNormSq (joinedCut i)
          (fullInverseTraceReversal (joinedCut i) (fun other => tensor i other + tensorDifference i other))
          (leafInclusion time point)) := by
    have htimePoint : (leafInclusion time point) 0 ≤ 0 := by
      simpa only [leafInclusion_zero] using htime.2
    rw [energyDensity_congr (hnegative i _ htimePoint) (hnegativeTensor i _ htimePoint),
      momentumNormSq_congr (hnegative i _ htimePoint) (hnegativeTensor i _ htimePoint)]
    exact hjoinedMargin i time htime point hpoint
  have hcutTrace (i point) (hpoint : point ∈ points i) :
      0 < fullNormalTrace (reference i (leafInclusion 0 point)) (differenceCut i (leafInclusion 0 point)) := by
    have hgerm := fullCutoffDifference_germ (difference i) cutLeft cutRight hcutLeft hcutOrder
      (leafInclusion 0 point) (by simp only [leafInclusion_zero, le_refl])
    dsimp only [differenceCut]
    rw [hgerm.self_of_nhds]
    exact htrace i point hpoint
  obtain ⟨left, right, innerThreshold, hleft, horder, hright, hinnerPositive, hinner⟩ :=
    exists_full_finite_transition_strict_dec reference differenceCut joinedCut tensor tensorDifference
      hreference hdifferenceCut hjoinedCut htensor htensorDifference (fun _ _ => rfl)
      hreferenceSymmetric hdifferenceCutSymmetric hjoinedCutSymmetric hreferenceDet hrow hzero
      points hpoints (fun i point hpoint => hreferencePositive i 0 ⟨le_rfl, hfuture.le⟩ point hpoint)
      hcutTrace gap hgap
      (fun i point hpoint => hreferenceMargin i 0 ⟨le_rfl, hfuture.le⟩ point hpoint)
      (fun i point hpoint => hjoinedCutMargin i 0 ⟨neg_nonpos.mpr hpast, le_rfl⟩ point hpoint)
  let region := fun i =>
    (fun pair : ℝ × SurfacePoint => leafInclusion pair.1 pair.2) '' (Icc (0 : ℝ) future ×ˢ points i)
  have hregion (i) : IsCompact (region i) :=
    (isCompact_Icc.prod (hpoints i)).image gaussianUncurryLeafInclusion_contDiff.continuous
  have houterExist (i) : ∃ radius : ℝ, 0 < radius ∧ ∀ parameter, |parameter| < radius →
      ∀ point ∈ region i, (fullOuterMetric (reference i) (differenceCut i) (parameter, point)).PosDef ∧
        gap i / 2 < fullOuterMargin (reference i) (differenceCut i) (tensor i) (parameter, point) := by
    refine exists_full_outer_margin_control (reference i) (differenceCut i) (tensor i)
      (hreference i) (hdifferenceCut i) (htensor i) (hreferenceSymmetric i) (hdifferenceCutSymmetric i)
      (region i) (hregion i) ?_ (gap i) (hgap i) ?_
    · rintro _ ⟨⟨time, point⟩, ⟨htime, hpoint⟩, rfl⟩
      exact hreferencePositive i time htime point hpoint
    · rintro _ ⟨⟨time, point⟩, ⟨htime, hpoint⟩, rfl⟩
      exact hreferenceMargin i time htime point hpoint
  choose radius hradius houter using houterExist
  let radiusMin := Finset.univ.inf' Finset.univ_nonempty radius
  have hradiusMin : 0 < radiusMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hradius i)
  have hradiusLe (i) : radiusMin ≤ radius i := Finset.inf'_le radius (Finset.mem_univ i)
  let threshold := max innerThreshold (max (2 / radiusMin) (2 / future))
  have hthreshold : 0 < threshold := hinnerPositive.trans_le (le_max_left _ _)
  refine ⟨left, right, threshold, hleft, horder, hright, hthreshold, ?_⟩
  intro i scale hscale
  have hscalePositive : 0 < scale := hthreshold.trans_le hscale
  have hleftPositive : 0 < left := lt_trans (by norm_num) hleft
  have hscaleInner : innerThreshold ≤ scale := (le_max_left _ _).trans hscale
  have hsmall : |scale⁻¹| < radiusMin := by
    rw [abs_of_pos (inv_pos.mpr hscalePositive)]
    apply (inv_lt_comm₀ hscalePositive hradiusMin).mpr
    have hproduct : 2 ≤ scale * radiusMin :=
      (div_le_iff₀ hradiusMin).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hscale))
    have hbound : 1 / radiusMin < scale := (div_lt_iff₀ hradiusMin).mpr (by linarith only [hproduct])
    simpa only [one_div] using hbound
  have hscaleFuture : 2 ≤ scale * future :=
    (div_le_iff₀ hfuture).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hscale))
  refine ⟨?_, ?_, ?_⟩
  · intro time htime point hpoint
    by_cases hnonnegative : 0 ≤ time
    · by_cases hinnerTime : scale * time ≤ 1
      · exact hinner i scale hscaleInner time hnonnegative hinnerTime point hpoint
      · have htail : 1 ≤ scale * time := (lt_of_not_ge hinnerTime).le
        have hregionPoint : leafInclusion time point ∈ region i :=
          ⟨(time,point),⟨⟨hnonnegative,htime.2⟩,hpoint⟩,rfl⟩
        have hout := houter i scale⁻¹ (hsmall.trans_le (hradiusLe i)) _ hregionPoint
        have hmetric : fullSmoothedMetric (reference i) (differenceCut i) scale (leafInclusion time point) =
            fullOuterMetric (reference i) (differenceCut i) (scale⁻¹, leafInclusion time point) := by
          simp only [fullSmoothedMetric, fullOuterMetric, CollarConstraint.gaussianInterpolationWeight,
            leafInclusion_zero, CollarConstraint.gaussianSmoothingCutoff_eq_terminal htail]
        exact transfer_outer_gap (hgap i) hout hmetric
          (fun hpositive => fullOuterMargin_actual (reference i) (differenceCut i) (tensor i) (tensorDifference i)
          (hreference i) (hdifferenceCut i) (htensor i) (htensorDifference i) (hreferenceSymmetric i)
          (hdifferenceCutSymmetric i) (hreferenceDet i) (hrow i) (hzero i)
          left right scale time horder hright.le hscalePositive.ne' htail point hpositive.det_pos.ne')
    · have hnonpositive : time ≤ 0 := (lt_of_not_ge hnonnegative).le
      have htimePoint : (leafInclusion time point) 0 ≤ 0 := by
        simpa only [leafInclusion_zero] using hnonpositive
      obtain ⟨hleaf, hmomentum⟩ := fullSmoothedFields_joined_germ (reference i) (differenceCut i) (joinedCut i)
        (tensor i) (tensorDifference i) (fun _ => rfl) left right scale hleftPositive horder hscalePositive
        (leafInclusion time point) htimePoint
      have hleafActual := hleaf.trans (hnegative i _ htimePoint)
      have htensorActual := fullInverseTraceReversal_congr hleafActual hmomentum
      refine ⟨?_, ?_⟩
      · rw [hleafActual.self_of_nhds]
        exact hjoinedPositive i time ⟨htime.1, hnonpositive⟩ point hpoint
      · rw [energyDensity_congr hleafActual htensorActual, momentumNormSq_congr hleafActual htensorActual]
        exact (show gap i / 4 < gap i by linarith only [hgap i]).trans_le
          (hjoinedMargin i time ⟨htime.1, hnonpositive⟩ point hpoint)
  · intro point
    have htime : (leafInclusion (-past) point) 0 ≤ 0 := by
      simpa only [leafInclusion_zero] using neg_nonpos.mpr hpast
    obtain ⟨hleaf, hmomentum⟩ := fullSmoothedFields_joined_germ (reference i) (differenceCut i) (joinedCut i)
      (tensor i) (tensorDifference i) (fun _ => rfl) left right scale hleftPositive horder hscalePositive
      (leafInclusion (-past) point) htime
    have hleafActual := hleaf.trans (hnegative i _ htime)
    exact ⟨hleafActual, fullInverseTraceReversal_congr hleafActual hmomentum⟩
  · intro point
    have htime : cutRight < (leafInclusion future point) 0 := by
      rw [leafInclusion_zero]
      dsimp only [cutRight]
      linarith only [hfuture]
    have hleaf := fullCutoffSmoothedMetric_reference_germ (reference i) (difference i)
      cutLeft cutRight scale hcutOrder (leafInclusion future point) htime
    have hmomentum := gaussianSmoothedMomentum_reference_germ (tensor i) (tensorDifference i)
      left right scale horder (leafInclusion future point) (by rw [leafInclusion_zero]; linarith only [hright, hscaleFuture])
    exact ⟨hleaf, fullInverseTraceReversal_congr hleaf hmomentum⟩

end

end JSPPenrose.CollarCoordinates
