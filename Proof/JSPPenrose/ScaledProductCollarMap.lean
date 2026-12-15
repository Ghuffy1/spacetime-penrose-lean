import JSPPenrose.OrientedProductCollarData
import JSPPenrose.NormalCollarCompactCoordinates
import JSPPenrose.IntervalInteriorChart

/-!
A time-rescaled product gives an explicit local diffeomorphism into a
compact native collar. Its inverse uses native time divided by the
nonzero scaling factor.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {nativeLeft nativeRight : ℝ} [Fact (nativeLeft < nativeRight)]

attribute [local instance] compactRechartProductChartedSpace compactRechartProductIsManifold

def compactTimeChart :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    OpenPartialHomeomorph (S × Icc nativeLeft nativeRight) (ℝ × S) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  exact compactHalfSpaceDiffeomorph.symm.toHomeomorph.toOpenPartialHomeomorph.trans
    (((OpenPartialHomeomorph.refl S).prod intervalInteriorChart).trans
      (Homeomorph.prodComm S ℝ).toOpenPartialHomeomorph)

omit [IsManifold (𝓡 2) ∞ S] in
theorem compactTimeChart_source :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    (compactTimeChart (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight)).source =
      {point | nativeLeft < point.2.val ∧ point.2.val < nativeRight} := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  ext point
  simp [compactTimeChart, intervalInteriorChart]
  rfl

omit [IsManifold (𝓡 2) ∞ S] in
theorem compactTimeChart_target :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    (compactTimeChart (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight)).target =
      Ioo nativeLeft nativeRight ×ˢ (univ : Set S) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  ext point
  simp [compactTimeChart, intervalInteriorChart]

omit [IsManifold (𝓡 2) ∞ S] in
theorem compactTimeChart_smooth :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (compactTimeChart (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight))
      compactTimeChart.source := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  let swap := Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S ℝ ∞
  have hproduct := ((show ContMDiff (𝓡 2) (𝓡 2) ∞ (id : S → S) from contMDiff_id).contMDiffOn (s := (univ : Set S))).prodMap
    (intervalInteriorChart_smooth (left := nativeLeft) (right := nativeRight))
  have hmap := swap.contMDiff.comp_contMDiffOn hproduct
  have h := hmap.comp compactHalfSpaceDiffeomorph.symm.contMDiff.contMDiffOn
    (s := compactTimeChart.source) (fun point hpoint => by
      rw [compactTimeChart_source] at hpoint
      exact ⟨mem_univ _, hpoint⟩)
  exact h

omit [IsManifold (𝓡 2) ∞ S] in
theorem compactTimeChart_inverse_smooth :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
      (compactTimeChart (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight)).symm
      (compactTimeChart (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight)).target := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  let swap := Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S ∞
  have hproduct := ((show ContMDiff (𝓡 2) (𝓡 2) ∞ (id : S → S) from contMDiff_id).contMDiffOn (s := (univ : Set S))).prodMap
    (intervalInteriorChart_inverse_smooth (left := nativeLeft) (right := nativeRight))
  have hmiddle := hproduct.comp swap.contMDiff.contMDiffOn
    (s := (compactTimeChart (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight)).target) (fun point hpoint => by
      rw [compactTimeChart_target] at hpoint
      exact ⟨mem_univ _, hpoint.1⟩)
  have h := compactHalfSpaceDiffeomorph.contMDiff.comp_contMDiffOn hmiddle
  exact h

def timeFirstScaling (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0) :
    (ℝ × S) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, ℝ).prod (𝓡 2)⟯ (ℝ × S) :=
  (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ S ∞).trans
    ((timeScaling weight hweight hnonzero).trans (Diffeomorph.prodComm (𝓡 2) 𝓘(ℝ, ℝ) S ℝ ∞))

omit [IsManifold (𝓡 2) ∞ S] in
theorem timeFirstScaling_apply (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0)
    (point : ℝ × S) : timeFirstScaling weight hweight hnonzero point =
      (point.1 * weight point.2, point.2) := rfl

def scaledProductCollar (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    OpenPartialHomeomorph (ℝ × S) (S × Icc nativeLeft nativeRight) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  exact (timeFirstScaling weight hweight hnonzero).toHomeomorph.toOpenPartialHomeomorph.trans
    compactTimeChart.symm

omit [IsManifold (𝓡 2) ∞ S] in
theorem scaledProductCollar_source (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero).source =
      {pair | nativeLeft < pair.1 * weight pair.2 ∧ pair.1 * weight pair.2 < nativeRight} := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  ext point
  simp [scaledProductCollar, compactTimeChart_target,
    timeFirstScaling_apply]

omit [IsManifold (𝓡 2) ∞ S] in
theorem scaledProductCollar_apply (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0)
    (point : ℝ × S) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero point =
      (point.2, projIcc nativeLeft nativeRight (Fact.out : nativeLeft < nativeRight).le
        (point.1 * weight point.2)) := rfl

omit [IsManifold (𝓡 2) ∞ S] in
theorem scaledProductCollar_smooth (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞
      (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero)
      (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero).source := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  let transform := timeFirstScaling weight hweight hnonzero
  have h := (compactTimeChart_inverse_smooth (S := S)
    (nativeLeft := nativeLeft) (nativeRight := nativeRight)).comp transform.contMDiff.contMDiffOn
    (s := (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero).source) (fun point hpoint => by
      rw [scaledProductCollar_source] at hpoint
      rw [compactTimeChart_target]
      exact ⟨hpoint, mem_univ _⟩)
  simpa only [scaledProductCollar, OpenPartialHomeomorph.coe_trans,
    Homeomorph.toOpenPartialHomeomorph_apply, Diffeomorph.coe_toHomeomorph,
    Function.comp_def, transform] using h

omit [IsManifold (𝓡 2) ∞ S] in
theorem scaledProductCollar_inverse_smooth (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero).symm
      (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero).target := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  let transform := timeFirstScaling weight hweight hnonzero
  have h := transform.symm.contMDiff.comp_contMDiffOn
    (compactTimeChart_smooth (S := S) (nativeLeft := nativeLeft) (nativeRight := nativeRight))
  have htarget : (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight)
      weight hweight hnonzero).target = compactTimeChart.source := by
    simp only [scaledProductCollar, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.symm_target, Homeomorph.toOpenPartialHomeomorph_target,
      Set.preimage_univ, Set.inter_univ]
  rw [htarget]
  simpa only [scaledProductCollar, OpenPartialHomeomorph.coe_trans_symm,
    Homeomorph.toOpenPartialHomeomorph_symm_apply, Diffeomorph.coe_toHomeomorph_symm,
    Function.comp_def, transform, OpenPartialHomeomorph.symm_symm] using h

omit [IsManifold (𝓡 2) ∞ S] in
theorem scaledProductCollar_recharted (weight : S → ℝ)
    (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight) (hnonzero : ∀ point, weight point ≠ 0)
    (point : ℝ × S)
    (hpoint : point ∈ (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight)
      weight hweight hnonzero).source) :
    letI : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
    rechartedInclusion (scaledProductCollar (nativeLeft := nativeLeft) (nativeRight := nativeRight) weight hweight hnonzero point) =
      timeScaling weight hweight hnonzero (point.2, point.1) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (S × Icc nativeLeft nativeRight) := compactHalfSpaceAtlas
  rw [scaledProductCollar_source] at hpoint
  change (point.2, ((projIcc nativeLeft nativeRight (Fact.out : nativeLeft < nativeRight).le
    (point.1 * weight point.2) : Icc nativeLeft nativeRight) : ℝ)) = (point.2, point.1 * weight point.2)
  rw [projIcc_of_mem (Fact.out : nativeLeft < nativeRight).le ⟨hpoint.1.le, hpoint.2.le⟩]

omit [IsManifold (𝓡 2) ∞ S] in
theorem exists_scaledProductCollar_container [CompactSpace S] [Nonempty S]
    (weight : S → ℝ) (hweight : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ weight)
    (hnonzero : ∀ point, weight point ≠ 0) (left right : ℝ) (_hinterval : left < right) :
    ∃ radius : ℝ, ∃ hradius : 0 < radius,
      letI : Fact (-radius < radius) := ⟨by linarith⟩
      ∀ point : S × Icc left right, NormalCollarData.timeFirstInclusion point ∈
        (scaledProductCollar (nativeLeft := -radius) (nativeRight := radius) weight hweight hnonzero).source := by
  obtain ⟨maximizer, _, hmax⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set S).Nonempty)
    hweight.continuous.abs.continuousOn
  let bound := |weight maximizer| + 1
  let extent := max |left| |right|
  let radius := extent * bound + 1
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  have hextent : 0 ≤ extent := (abs_nonneg left).trans (le_max_left _ _)
  have hradius : 0 < radius := by dsimp only [radius]; positivity
  refine ⟨radius, hradius, ?_⟩
  let : Fact (-radius < radius) := ⟨by linarith⟩
  intro point
  rw [scaledProductCollar_source]
  change -radius < point.2.val * weight point.1 ∧ point.2.val * weight point.1 < radius
  have htime : |point.2.val| ≤ extent := abs_le.mpr ⟨by
      have h := neg_abs_le left
      have he := le_max_left |left| |right|
      linarith only [h, he, point.2.property.1],
    point.2.property.2.trans ((le_abs_self right).trans (le_max_right _ _))⟩
  have hw : |weight point.1| ≤ bound := by
    have h : |weight point.1| ≤ |weight maximizer| := hmax (mem_univ point.1)
    dsimp only [bound]
    linarith
  have hproduct : |point.2.val * weight point.1| ≤ extent * bound := by
    rw [abs_mul]
    exact mul_le_mul htime hw (abs_nonneg _) hextent
  have hstrict : |point.2.val * weight point.1| < radius := by
    dsimp only [radius]
    linarith
  exact abs_lt.mp hstrict

end

end JSPPenrose.ProductCollar
