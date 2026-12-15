import JSPPenrose.NormalCollarStripCutoff
import JSPPenrose.NormalCollarPullbackCancellation

/-!
The cutoff placement also works above a variable lower graph. It uses
field equality throughout the retained part of the large collar, while
the constraint input is confined to its actual retained time range.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 100000

namespace JSPPenrose.NormalCollarData

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] {left right : ℝ} [Fact (left < right)]

theorem exists_variable_retained_transplant
    (original : SmoothInitialData M)
    (collar : OpenPartialHomeomorph (ℝ × S) M)
    (hforward : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source)
    (hbackward : ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target)
    (outerRadius : ℝ)
    (hsource : collar.source = Ioo (-outerRadius) outerRadius ×ˢ (univ : Set S))
    (hcontained : ∀ point : S × Icc left right, timeFirstInclusion point ∈ collar.source)
    (radius : ℝ) (hradius : 0 < radius)
    (hleft : left < -radius) (hright : radius < right) (houter : radius < outerRadius)
    (height : S → ℝ)
    (hheightBound : ∀ point, height point ≤ radius / 2)
    (supply : ℝ) :
    let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
    let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
    ∀ incoming : SmoothInitialData (S × Icc left right),
      (∀ point : S × Icc left right,
        -height point.1 ≤ compactTime point → compactTime point < radius →
        supply ≤ incoming.intrinsicEnergyDensity point - Real.sqrt (incoming.intrinsicMomentumNormSq point)) →
      (∀ point : S × Icc left right, 2 * radius / 3 < compactTime point →
        incoming.metric.inner point = (compactInitialData original collar hforward hbackward hcontained).metric.inner point ∧
        incoming.secondFundamentalForm point =
          (compactInitialData original collar hforward hbackward hcontained).secondFundamentalForm point) →
      ∃ result : SmoothInitialData M,
        (∀ point ∈ openStrip collar radius,
          -height (collar.symm point).2 ≤ (collar.symm point).1 →
          supply ≤ result.intrinsicEnergyDensity point - Real.sqrt (result.intrinsicMomentumNormSq point)) ∧
        (∀ point ∉ openStrip collar radius, ∀ᶠ other in 𝓝 point,
          result.metric.inner other = original.metric.inner other ∧
          result.secondFundamentalForm other = original.secondFundamentalForm other) ∧
        (∀ point ∈ openStrip collar radius,
          -height (collar.symm point).2 ≤ (collar.symm point).1 →
          ∀ᶠ other in 𝓝 point,
            result.metric.inner other = SmoothMetricPullback.form incoming.metric (compactInverse (left := left) (right := right) collar) other ∧
            result.secondFundamentalForm other =
              SmoothMetricPullback.tensor incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar) other) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc left right) := ProductCollar.compactHalfSpaceAtlas
  let : IsManifold (𝓡∂ 3) ∞ (S × Icc left right) := ProductCollar.compactHalfSpace_isManifold
  dsimp only
  intro incoming hconstraint horiginal
  let innerRadius := 3 * radius / 4
  have hinner : innerRadius < radius := by dsimp only [innerRadius]; linarith
  obtain ⟨cutoff, hcutoff, _hcompact, hrange, hone, hsupport⟩ :=
    exists_strip_cutoff collar outerRadius innerRadius radius hsource hinner houter
  let domain := inverseStrip (left := left) (right := right) collar
  have hopen : IsOpen domain := inverseStrip_isOpen (left := left) (right := right) collar
  have hsupportDomain : tsupport cutoff ⊆ domain := by
    intro point hpoint
    have hstrip := (mem_openStrip_iff collar outerRadius radius hsource houter.le point).mp (hsupport hpoint)
    exact ⟨hstrip.1, hleft.trans hstrip.2.1, hstrip.2.2.trans hright⟩
  let result := original.supportedPullbackData incoming (compactInverse (left := left) (right := right) collar) domain hopen
    (compactInverse_smoothOn (left := left) (right := right) collar hbackward)
    (compactInverse_differential_injective collar hforward hbackward hcontained)
    cutoff hcutoff hsupportDomain hrange
  have hpullbackOriginal (point : M) (hpoint : point ∈ domain)
      (htime : innerRadius < (collar.symm point).1) :
      SmoothMetricPullback.form incoming.metric (compactInverse (left := left) (right := right) collar) point = original.metric.inner point ∧
        SmoothMetricPullback.tensor incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar) point =
          original.secondFundamentalForm point := by
    have htimeValue : compactTime (compactInverse (left := left) (right := right) collar point) =
        (collar.symm point).1 := by
      change ((projIcc left right (Fact.out : left < right).le (collar.symm point).1 : Icc left right) : ℝ) = _
      rw [projIcc_of_mem (Fact.out : left < right).le ⟨hpoint.2.1.le, hpoint.2.2.le⟩]
    have hsame := horiginal (compactInverse (left := left) (right := right) collar point) (by rw [htimeValue]; dsimp only [innerRadius] at htime; linarith)
    have hcancel := original_pullback_cancellation original collar hforward hbackward hcontained point hpoint
    constructor
    · change (incoming.metric.inner (compactInverse (left := left) (right := right) collar point)).bilinearComp _ _ = _
      rw [hsame.1]
      exact hcancel.1
    · change (incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar point)).bilinearComp _ _ = _
      rw [hsame.2]
      exact hcancel.2
  have hselected (point : M) (hpoint : point ∈ domain)
      (htime : -innerRadius ≤ (collar.symm point).1) :
      result.metric.inner point = SmoothMetricPullback.form incoming.metric (compactInverse (left := left) (right := right) collar) point ∧
        result.secondFundamentalForm point =
          SmoothMetricPullback.tensor incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar) point := by
    by_cases hclosed : point ∈ closedStrip collar innerRadius
    · exact original.supportedPullbackData_eq_incoming_at incoming (compactInverse (left := left) (right := right) collar) domain hopen
        (compactInverse_smoothOn (left := left) (right := right) collar hbackward)
        (compactInverse_differential_injective collar hforward hbackward hcontained)
        cutoff hcutoff hsupportDomain hrange point (hone hclosed)
    · have hlate : innerRadius < (collar.symm point).1 := by
        by_contra hnot
        apply hclosed
        exact (mem_closedStrip_iff collar outerRadius innerRadius hsource (hinner.trans houter) point).mpr
          ⟨hpoint.1, htime, le_of_not_gt hnot⟩
      obtain ⟨hmetric, htensor⟩ := hpullbackOriginal point hpoint hlate
      constructor
      · change original.metric.inner point + cutoff point •
          (SmoothMetricPullback.form incoming.metric (compactInverse (left := left) (right := right) collar) point - original.metric.inner point) = _
        rw [hmetric]
        ext u v
        simp
      · change original.secondFundamentalForm point + cutoff point •
          (SmoothMetricPullback.tensor incoming.secondFundamentalForm (compactInverse (left := left) (right := right) collar) point -
            original.secondFundamentalForm point) = _
        rw [htensor]
        ext u v
        simp
  let selectedRegion := domain ∩ {point | -innerRadius < (collar.symm point).1}
  have hopenSelected : IsOpen selectedRegion := by
    have htimeOpen : IsOpen (collar.target ∩
        (fun value => (collar.symm value).1) ⁻¹' Ioi (-innerRadius)) :=
      (continuous_fst.comp_continuousOn collar.continuousOn_symm).isOpen_inter_preimage
        collar.open_target isOpen_Ioi
    have heq : selectedRegion = domain ∩
        (collar.target ∩ (fun value => (collar.symm value).1) ⁻¹' Ioi (-innerRadius)) := by
      ext point
      constructor
      · intro h; exact ⟨h.1, h.1.1, h.2⟩
      · intro h; exact ⟨h.1, h.2.2⟩
    rw [heq]
    exact hopen.inter htimeOpen
  have hconstraints := transplanted_constraint_densities collar hforward hbackward hcontained
    incoming result selectedRegion hopenSelected inter_subset_left
    (fun point hpoint => hselected point hpoint.1 hpoint.2.le)
  have hzero (point : M) (hpoint : point ∉ tsupport cutoff) :
      result.metric.inner point = original.metric.inner point ∧
        result.secondFundamentalForm point = original.secondFundamentalForm point :=
    original.supportedPullbackData_eq_original_at incoming (compactInverse (left := left) (right := right) collar) domain hopen
      (compactInverse_smoothOn (left := left) (right := right) collar hbackward)
      (compactInverse_differential_injective collar hforward hbackward hcontained)
      cutoff hcutoff hsupportDomain hrange point (image_eq_zero_of_notMem_tsupport hpoint)
  refine ⟨result, ?_, ?_, ?_⟩
  · intro point hpoint hretainedTime
    have hstrip := (mem_openStrip_iff collar outerRadius radius hsource houter.le point).mp hpoint
    have hdomain : point ∈ domain := ⟨hstrip.1, hleft.trans hstrip.2.1, hstrip.2.2.trans hright⟩
    have hselectedPoint : point ∈ selectedRegion := by
      refine ⟨hdomain, ?_⟩
      have hbound := hheightBound (collar.symm point).2
      change -innerRadius < (collar.symm point).1
      dsimp only [innerRadius]
      linarith only [hretainedTime, hbound, hradius]
    have h := hconstraints point hselectedPoint
    have htime : compactTime (compactInverse (left := left) (right := right) collar point) =
        (collar.symm point).1 := by
      change ((projIcc left right (Fact.out : left < right).le (collar.symm point).1 : Icc left right) : ℝ) = _
      rw [projIcc_of_mem (Fact.out : left < right).le ⟨hdomain.2.1.le, hdomain.2.2.le⟩]
    have hincoming := hconstraint (compactInverse (left := left) (right := right) collar point) (by
      change -height (collar.symm point).2 ≤ compactTime (compactInverse (left := left) (right := right) collar point)
      rw [htime]
      exact hretainedTime)
      (by rw [htime]; exact hstrip.2.2)
    rw [h.1, h.2]
    exact hincoming
  · intro point hpoint
    have hmodified : point ∉ tsupport cutoff := fun ht => hpoint (hsupport ht)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hmodified] with other hother
    exact hzero other hother
  · intro point hpoint htime
    have hstrip := (mem_openStrip_iff collar outerRadius radius hsource houter.le point).mp hpoint
    have hselectedPoint : point ∈ selectedRegion := by
      refine ⟨⟨hstrip.1, hleft.trans hstrip.2.1, hstrip.2.2.trans hright⟩, ?_⟩
      have hbound := hheightBound (collar.symm point).2
      change -innerRadius < (collar.symm point).1
      dsimp only [innerRadius]
      linarith only [htime, hbound, hradius]
    filter_upwards [hopenSelected.mem_nhds hselectedPoint] with other hother
    exact hselected other hother.1 hother.2.le

end

end JSPPenrose.NormalCollarData
