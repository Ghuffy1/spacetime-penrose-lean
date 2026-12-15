module

public import JSPPenrose.CompactVectorPerturbationDomain
public import JSPPenrose.ChartLocalization
public import JSPPenrose.CoordinateFrame

/-!
Compactly supported coordinate vector fields generate actual global
smooth manifold motions. A common two-sided parameter interval preserves
the chart target and gives closed embeddings with injective differentials.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

def compactVectorMotion (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) (parameter : ℝ) : M → M :=
  ChartLocalization.localize chart.chart.toPartialHomeomorph
    (CompactVectorPerturbation.map vector parameter)

theorem compactVectorMotion_zero (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) (point : M) :
    chart.compactVectorMotion vector 0 point = point := by
  by_cases hpoint : point ∈ chart.chart.source
  · rw [compactVectorMotion, ChartLocalization.localize_of_mem _ _ hpoint,
      CompactVectorPerturbation.map_zero, OpenPartialHomeomorph.coe_toPartialHomeomorph]
    simpa +instances only using! chart.chart.left_inv hpoint
  · exact ChartLocalization.localize_of_not_mem _ _ hpoint

theorem compactVectorMotion_eq_self_off (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) (parameter : ℝ) {point : M}
    (hpoint : point ∉ chart.chart.symm '' tsupport vector) :
    chart.compactVectorMotion vector parameter point = point := by
  apply ChartLocalization.localize_eq_self_off
    (motionSet := chart.chart.symm '' tsupport vector) _ _ ?_ hpoint
  intro other hother houtside
  apply CompactVectorPerturbation.map_eq_self_off
  intro hsupport
  exact houtside ⟨chart.chart other, hsupport, chart.chart.left_inv hother⟩

theorem compactVectorMotion_joint_smooth (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) (hsmooth : ContDiff ℝ ∞ vector)
    (hsupport : HasCompactSupport vector) (htarget : tsupport vector ⊆ chart.chart.target)
    (parameters : Set ℝ)
    (hmaps : ∀ parameter ∈ parameters,
      MapsTo (CompactVectorPerturbation.map vector parameter) chart.chart.target chart.chart.target) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => chart.compactVectorMotion vector pair.1 pair.2)
      (parameters ×ˢ univ) := by
  have hmotionCompact : IsCompact (chart.chart.symm '' tsupport vector) :=
    hsupport.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget)
  have hmotionSource : chart.chart.symm '' tsupport vector ⊆ chart.chart.source := by
    rintro _ ⟨coordinate, hcoordinate, rfl⟩
    exact chart.chart.map_target (htarget hcoordinate)
  have hcoordinates : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
      𝓘(ℝ, ℝ × SpatialPoint) ∞ (fun pair : ℝ × M => (pair.1, chart.chart pair.2))
      (parameters ×ˢ chart.chart.source) :=
    contMDiffOn_fst.prodMk_space
      (chart.chart_smooth.comp contMDiffOn_snd (fun _ hpair => hpair.2))
  have hlocal : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
      (fun pair : ℝ × M => chart.compactVectorMotion vector pair.1 pair.2)
      (parameters ×ˢ chart.chart.source) := by
    have hcomposition := chart.inverse_smooth.comp
      ((CompactVectorPerturbation.joint_contDiff hsmooth).contMDiff.comp_contMDiffOn hcoordinates)
      (fun pair hpair => hmaps pair.1 hpair.1 (chart.chart.map_source hpair.2))
    exact hcomposition.congr (fun pair hpair =>
      ChartLocalization.localize_of_mem chart.chart.toPartialHomeomorph _ hpair.2)
  intro pair hpair
  by_cases hsource : pair.2 ∈ chart.chart.source
  · apply (hlocal pair ⟨hpair.1, hsource⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds
        ((chart.chart.open_source.preimage continuous_snd).mem_nhds hsource)] with other hother hsourceOther
    exact ⟨hother.1, hsourceOther⟩
  · have houtside : pair.2 ∉ chart.chart.symm '' tsupport vector :=
      fun hmember => hsource (hmotionSource hmember)
    apply contMDiffWithinAt_snd.congr_of_eventuallyEq_of_mem _ hpair
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((hmotionCompact.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds houtside)]
      with other hother
    exact chart.compactVectorMotion_eq_self_off vector other.1 hother

theorem compactVectorMotion_hasMFDerivAt_zero (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) {point : M} (hpoint : point ∈ chart.chart.source) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
      (fun parameter : ℝ => chart.compactVectorMotion vector parameter point) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (chart.inverseDifferential (chart.chart point) (vector (chart.chart point)))) := by
  have hcoordinate := (CompactVectorPerturbation.hasDerivAt_zero vector (chart.chart point)).hasFDerivAt.hasMFDerivAt
  have hinverse : MDifferentiableAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.chart.symm
      (CompactVectorPerturbation.map vector 0 (chart.chart point)) := by
    rw [CompactVectorPerturbation.map_zero]
    exact chart.chart_differentiable.mdifferentiableAt_symm (chart.chart.map_source hpoint)
  have hchain := hinverse.hasMFDerivAt.comp 0 hcoordinate
  have hformula : (fun parameter : ℝ => chart.compactVectorMotion vector parameter point) =
      fun parameter => chart.chart.symm (CompactVectorPerturbation.map vector parameter (chart.chart point)) := by
    funext parameter
    exact ChartLocalization.localize_of_mem _ _ hpoint
  rw [hformula]
  apply hchain.congr_mfderiv
  have hlinear :
      chart.inverseDifferential (chart.chart point) ∘L
          ContinuousLinearMap.toSpanSingleton ℝ (vector (chart.chart point)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight
          (chart.inverseDifferential (chart.chart point) (vector (chart.chart point))) := by
    rw [ContinuousLinearMap.comp_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
  rw [CompactVectorPerturbation.map_zero]
  simpa +instances only [inverseDifferential] using! hlinear

theorem compactVectorMotion_mfderiv_injective (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) (hsmooth : ContDiff ℝ ∞ vector)
    (hsupport : HasCompactSupport vector) (htarget : tsupport vector ⊆ chart.chart.target)
    (parameter : ℝ)
    (hmaps : MapsTo (CompactVectorPerturbation.map vector parameter) chart.chart.target chart.chart.target)
    (hinjective : ∀ coordinate,
      Function.Injective (fderiv ℝ (CompactVectorPerturbation.map vector parameter) coordinate))
    (point : M) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (chart.compactVectorMotion vector parameter) point) := by
  by_cases hpoint : point ∈ chart.chart.source
  · let coordinateMap := CompactVectorPerturbation.map vector parameter
    let innerMap := coordinateMap ∘ chart.chart
    have hchart := chart.chart_differentiable.mdifferentiableAt hpoint
    have hcoordinate : MDifferentiableAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint)
        coordinateMap (chart.chart point) :=
      ((CompactVectorPerturbation.joint_contDiff hsmooth).comp
        (contDiff_const.prodMk contDiff_id)).contMDiff.mdifferentiableAt (by simp)
    have hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) innerMap point :=
      hcoordinate.comp point hchart
    have hinnerTarget : innerMap point ∈ chart.chart.target := hmaps (chart.chart.map_source hpoint)
    have hinverse := chart.chart_differentiable.mdifferentiableAt_symm hinnerTarget
    have hlocal : chart.compactVectorMotion vector parameter =ᶠ[𝓝 point] chart.chart.symm ∘ innerMap := by
      filter_upwards [chart.chart.open_source.mem_nhds hpoint] with other hother
      exact ChartLocalization.localize_of_mem _ _ hother
    rw [hlocal.mfderiv_eq, mfderiv_comp point hinverse hinner,
      mfderiv_comp point hcoordinate hchart, mfderiv_eq_fderiv]
    exact (chart.inverseDifferential_injective hinnerTarget).comp
      ((hinjective (chart.chart point)).comp (chart.chartDifferential_isInvertible hpoint).injective)
  · have hmotionCompact : IsCompact (chart.chart.symm '' tsupport vector) :=
      hsupport.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget)
    have houtside : point ∉ chart.chart.symm '' tsupport vector := by
      rintro ⟨coordinate, hcoordinate, rfl⟩
      exact hpoint (chart.chart.map_target (htarget hcoordinate))
    have hlocal : chart.compactVectorMotion vector parameter =ᶠ[𝓝 point] id := by
      filter_upwards [hmotionCompact.isClosed.isOpen_compl.mem_nhds houtside] with other hother
      exact chart.compactVectorMotion_eq_self_off vector parameter hother
    rw [hlocal.mfderiv_eq, mfderiv_id]
    exact Function.injective_id

theorem exists_compactVectorMotion_interval (chart : SmoothCoordinateChart M)
    (vector : SpatialPoint → SpatialPoint) (hsmooth : ContDiff ℝ ∞ vector)
    (hsupport : HasCompactSupport vector) (htarget : tsupport vector ⊆ chart.chart.target) :
    ∃ radius > (0 : ℝ),
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞
        (fun pair : ℝ × M => chart.compactVectorMotion vector pair.1 pair.2)
        (Ioo (-radius) radius ×ˢ univ) ∧
      ∀ parameter, |parameter| < radius →
        IsClosedEmbedding (chart.compactVectorMotion vector parameter) ∧
        ∀ point, Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3)
          (chart.compactVectorMotion vector parameter) point) := by
  obtain ⟨radius, hradius, hregular⟩ :=
    CompactVectorPerturbation.exists_regular_target_interval hsupport hsmooth
      chart.chart.target chart.chart.open_target htarget
  have hmap : ∀ parameter ∈ Ioo (-radius) radius,
      MapsTo (CompactVectorPerturbation.map vector parameter) chart.chart.target chart.chart.target := by
    intro parameter hparameter
    exact (hregular parameter (abs_lt.mpr hparameter)).2.2
  refine ⟨radius, hradius,
    chart.compactVectorMotion_joint_smooth vector hsmooth hsupport htarget _ hmap, ?_⟩
  intro parameter hparameter
  have h := hregular parameter hparameter
  refine ⟨?_, fun point => chart.compactVectorMotion_mfderiv_injective vector hsmooth hsupport htarget
    parameter h.2.2 (fun coordinate => (h.2.1 coordinate).injective) point⟩
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  apply ChartLocalization.localize_isClosedEmbedding chart.chart.toPartialHomeomorph _ chart.chart.open_source
    h.1.continuous.continuousOn (fun _ _ _ _ hequal => h.1.injective hequal) h.2.2
    (hsupport.image_of_continuousOn (chart.chart.continuousOn_symm.mono htarget))
    (by rintro _ ⟨coordinate, hcoordinate, rfl⟩; exact chart.chart.map_target (htarget hcoordinate))
  intro point hpoint houtside
  apply CompactVectorPerturbation.map_eq_self_off
  intro hsupportPoint
  exact houtside ⟨chart.chart point, hsupportPoint, chart.chart.left_inv hpoint⟩

end

end JSPPenrose.SmoothCoordinateChart
