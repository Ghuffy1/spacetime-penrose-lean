module

public import JSPPenrose.EmbeddedImageCoordinates
public import JSPPenrose.InteriorEuclideanChart
public import JSPPenrose.SmoothClosedSurface

/-!
Local defining coordinates for smooth embedded surfaces at interior points.
The construction uses the injective differential of the inclusion directly.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem exists_surface_straightening (map : S → M)
    (hsmooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) map point))
    (point : S) (hinterior : (𝓡∂ 3).IsInteriorPoint (map point)) :
    ∃ chart : OpenPartialHomeomorph M (SurfacePoint × ℝ),
      map point ∈ chart.source ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ chart chart.source ∧
      ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ chart.symm chart.target ∧
      (∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ range map) ∧
      ∀ᶠ other in 𝓝 point, chart (map other) = ((chartAt SurfacePoint point) other, 0) := by
  let sourceChart := chartAt SurfacePoint point
  obtain ⟨ambient, hambient, hpreimage⟩ :=
    hembedding.isInducing.isOpen_iff.mp sourceChart.open_source
  have hambientBase : map point ∈ ambient := by
    change point ∈ map ⁻¹' ambient
    rw [hpreimage]
    exact mem_chart_source SurfacePoint point
  let targetChart := (interiorEuclideanChart (map point)).restrOpen ambient hambient
  have htargetBase : map point ∈ targetChart.source :=
    ⟨mem_interiorEuclideanChart_source hinterior, hambientBase⟩
  have htargetSmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞ targetChart targetChart.source :=
    (interiorEuclideanChart_smooth (map point)).mono inter_subset_left
  have htargetInverse : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
      targetChart.symm targetChart.target :=
    (interiorEuclideanChart_symm_smooth (map point)).mono inter_subset_left
  have htargetDifferentiable : targetChart.MDifferentiable (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) :=
    ⟨htargetSmooth.mdifferentiableOn (by simp), htargetInverse.mdifferentiableOn (by simp)⟩
  let domain := sourceChart.target ∩ sourceChart.symm ⁻¹' map ⁻¹' targetChart.source
  let coordinateMap := targetChart ∘ map ∘ sourceChart.symm
  have hdomain : IsOpen domain :=
    sourceChart.symm.isOpen_inter_preimage (targetChart.open_source.preimage hsmooth.continuous)
  let coordinate := sourceChart point
  have hcoordinate : coordinate ∈ domain := by
    refine ⟨sourceChart.map_source (mem_chart_source SurfacePoint point), ?_⟩
    change map (sourceChart.symm (sourceChart point)) ∈ targetChart.source
    rw [sourceChart.left_inv (mem_chart_source SurfacePoint point)]
    exact htargetBase
  have hsourceSmooth : ContMDiffOn (𝓡 2) (𝓡 2) ∞ sourceChart.symm sourceChart.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas point)
  have hcoordinateSmooth : ContDiffOn ℝ ∞ coordinateMap domain := by
    have hmanifold : ContMDiffOn (𝓡 2) 𝓘(ℝ, SpatialPoint) ∞ coordinateMap domain :=
      htargetSmooth.comp
        (hsmooth.comp_contMDiffOn (hsourceSmooth.mono inter_subset_left)) (fun _ hother => hother.2)
    exact hmanifold.contDiffOn
  have hsourceEmbedding : IsEmbedding (fun other : domain => sourceChart.symm other.val) :=
    sourceChart.symm.isEmbedding_restrict.comp (IsEmbedding.inclusion (show domain ⊆ sourceChart.target
      from inter_subset_left))
  have hcoordinateEmbedding : IsEmbedding (fun other : domain => coordinateMap other.val) :=
    targetChart.isEmbedding_restrict.comp
      ((hembedding.comp hsourceEmbedding).codRestrict targetChart.source (fun other => other.property.2))
  have hsourceDifferentiable : sourceChart.symm.MDifferentiable (𝓡 2) (𝓡 2) :=
    (mdifferentiable_chart (I := 𝓡 2) point).symm
  have hinput := hsourceDifferentiable.mdifferentiableAt hcoordinate.1
  have hmiddle := hsmooth.mdifferentiable (by simp) (sourceChart.symm coordinate)
  have houtput := htargetDifferentiable.mdifferentiableAt hcoordinate.2
  have hmanifoldInjective : Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, SpatialPoint) coordinateMap coordinate) := by
    change Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, SpatialPoint)
      (targetChart ∘ (map ∘ sourceChart.symm)) coordinate)
    rw [mfderiv_comp coordinate houtput (hmiddle.comp coordinate hinput),
      mfderiv_comp coordinate hmiddle hinput]
    exact (htargetDifferentiable.mfderiv_injective hcoordinate.2).comp
      ((hinjective (sourceChart.symm coordinate)).comp
        (hsourceDifferentiable.mfderiv_injective hcoordinate.1))
  have hcoordinateInjective : Function.Injective (fderiv ℝ coordinateMap coordinate) := by
    intro first second hequal
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) coordinate).symm.injective
    apply hmanifoldInjective
    rw [mfderiv_eq_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hequal]
  obtain ⟨localChart, hlocalBase, hlocalSmooth, hlocalInverse, hlocalZero, hlocalParametrization⟩ :=
    exists_codimension_one_embedding_straightening
      (by simp [SurfacePoint, SpatialPoint]) hdomain hcoordinateSmooth hcoordinate
      hcoordinateEmbedding hcoordinateInjective
  have hlocalTarget : targetChart (map point) ∈ localChart.source := by
    simpa only [coordinateMap, coordinate, Function.comp_apply,
      sourceChart.left_inv (mem_chart_source SurfacePoint point)] using hlocalBase
  let chart := targetChart.trans localChart
  have hchartSmooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ chart chart.source :=
    hlocalSmooth.contMDiffOn.comp (htargetSmooth.mono inter_subset_left) inter_subset_right
  have hchartInverse : ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ chart.symm chart.target :=
    htargetInverse.comp (hlocalInverse.contMDiffOn.mono inter_subset_left) inter_subset_right
  refine ⟨chart, ⟨htargetBase, hlocalTarget⟩, hchartSmooth, hchartInverse, ?_, ?_⟩
  · intro other hother
    change (localChart (targetChart other)).2 = 0 ↔ other ∈ range map
    rw [hlocalZero (targetChart other) hother.2]
    constructor
    · rintro ⟨original, horiginal, hequal⟩
      refine ⟨sourceChart.symm original, ?_⟩
      exact targetChart.injOn horiginal.2 hother.1 hequal
    · rintro ⟨original, rfl⟩
      have horiginal : original ∈ sourceChart.source := by
        rw [← hpreimage]
        exact hother.1.2
      refine ⟨sourceChart original, ⟨sourceChart.map_source horiginal, ?_⟩, ?_⟩
      · change map (sourceChart.symm (sourceChart original)) ∈ targetChart.source
        rw [sourceChart.left_inv horiginal]
        exact hother.1
      · change targetChart (map (sourceChart.symm (sourceChart original))) = targetChart (map original)
        rw [sourceChart.left_inv horiginal]
  · have hcontinuous := sourceChart.continuousAt (mem_chart_source SurfacePoint point)
    filter_upwards [hcontinuous.tendsto.eventually hlocalParametrization,
      sourceChart.open_source.mem_nhds (mem_chart_source SurfacePoint point)] with other hparam hother
    change localChart (targetChart (map (sourceChart.symm (sourceChart other)))) =
      (sourceChart other, 0) at hparam
    rw [sourceChart.left_inv hother] at hparam
    exact hparam

theorem exists_surface_image_coordinates (map : S → M)
    (hsmooth : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ map) (hembedding : IsEmbedding map)
    (hinjective : ∀ point, Function.Injective (mfderiv (𝓡 2) (𝓡∂ 3) map point))
    (point : S) (hinterior : (𝓡∂ 3).IsInteriorPoint (map point)) :
    ∃ chart : OpenPartialHomeomorph M (SurfacePoint × ℝ),
      map point ∈ chart.source ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ chart chart.source ∧
      ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ chart.symm chart.target ∧
      ∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ range map := by
  obtain ⟨chart, hbase, hforward, hinverse, hzero, -⟩ :=
    exists_surface_straightening map hsmooth hembedding hinjective point hinterior
  exact ⟨chart, hbase, hforward, hinverse, hzero⟩

namespace SmoothClosedSurface

theorem exists_local_chart (surface : SmoothClosedSurface M) (point : surface.carrier)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (point : M)) :
    ∃ chart : OpenPartialHomeomorph M (SurfacePoint × ℝ),
      (point : M) ∈ chart.source ∧
      ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ chart chart.source ∧
      ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ chart.symm chart.target ∧
      ∀ other ∈ chart.source, (chart other).2 = 0 ↔ other ∈ surface.carrier := by
  simpa only [Subtype.range_coe] using exists_surface_image_coordinates
    (Subtype.val : surface.carrier → M) surface.inclusion_smooth surface.inclusion_isEmbedding
    surface.differential_injective point hinterior

theorem exists_local_definingFunction (surface : SmoothClosedSurface M) (point : surface.carrier)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (point : M)) :
    ∃ function : M → ℝ, ∀ᶠ other in 𝓝 (point : M),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function other ∧
      mvfderiv (I := 𝓡∂ 3) function other ≠ 0 ∧
      (function other = 0 ↔ other ∈ surface.carrier) := by
  obtain ⟨chart, hpoint, hforward, hinverse, hzero⟩ := surface.exists_local_chart point hinterior
  let projection : (SurfacePoint × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ SurfacePoint ℝ
  let function := projection ∘ chart
  have hdifferentiable : chart.MDifferentiable (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) :=
    ⟨hforward.mdifferentiableOn (by simp), hinverse.mdifferentiableOn (by simp)⟩
  refine ⟨function, ?_⟩
  filter_upwards [chart.open_source.mem_nhds hpoint] with other hother
  have hsmooth : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function other :=
    projection.contDiff.contMDiff.contMDiffAt.comp other
      ((hforward other hother).contMDiffAt (chart.open_source.mem_nhds hother))
  have hregular : mvfderiv (I := 𝓡∂ 3) function other ≠ 0 := by
    obtain ⟨vector, hvector⟩ := hdifferentiable.mfderiv_surjective hother (0, 1)
    have hchain := mvfderiv_comp_apply other projection.differentiableAt.mdifferentiableAt
      (hdifferentiable.mdifferentiableAt hother) vector
    rw [mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hchain
    change mvfderiv (I := 𝓡∂ 3) function other vector =
      projection (mfderiv (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) chart other vector) at hchain
    intro hvanish
    rw [hvanish, zero_apply, hvector] at hchain
    norm_num [projection] at hchain
  exact ⟨hsmooth, hregular, hzero other hother⟩

end SmoothClosedSurface

end

end JSPPenrose
