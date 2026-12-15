module

public import JSPPenrose.SurfaceRegionSide
public import JSPPenrose.BoundaryModel
public import JSPPenrose.NeumannReflection
public import JSPPenrose.GlobalInitialData

/-!
Smooth product coordinates for an embedded hypersurface in the manifold
interior. Their spatial reparameterizations orient a regular closed region
as the nonpositive side of the first coordinate.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

variable {surface : EmbeddedSurface M S} {point : S}

theorem linearizedChart_contMDiffOn
    (immersion : IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞
      (linearizedChart immersion) (linearizedChart immersion).source := by
  rw [linearizedChart_source]
  change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞
    (immersion.equiv.symm ∘ immersion.codChart.extend (𝓡∂ 3)) immersion.codChart.source
  exact immersion.equiv.symm.contDiff.contMDiff.comp_contMDiffOn
    (immersion.codChart.contMDiffOn_extend immersion.codChart_mem_maximalAtlas)

theorem linearizedChart_symm_contMDiffOn
    (immersion : IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞
      (linearizedChart immersion).symm (linearizedChart immersion).target := by
  have hinverse : ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
      (immersion.codChart.extend (𝓡∂ 3)).symm
      (immersion.codChart.extend (𝓡∂ 3)).target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact contMDiffOn_extend_symm immersion.codChart_mem_maximalAtlas
  change ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞
    ((immersion.codChart.extend (𝓡∂ 3)).symm ∘ immersion.equiv) _
  apply hinverse.comp immersion.equiv.contDiff.contMDiff.contMDiffOn
  intro coordinate hcoordinate
  rwa [linearizedChart_target] at hcoordinate

structure SmoothProductChart (surface : EmbeddedSurface M S) (point : S)
    extends surface.ProductChart point where
  chart_smooth : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SurfacePoint × ℝ) ∞ chart chart.source
  inverse_smooth : ContMDiffOn 𝓘(ℝ, SurfacePoint × ℝ) (𝓡∂ 3) ∞ chart.symm chart.target
  source_interior : ∀ x ∈ chart.source, (𝓡∂ 3).IsInteriorPoint x

theorem exists_smoothProductChart (surface : EmbeddedSurface M S) (point : S)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    Nonempty (surface.SmoothProductChart point) := by
  let immersion := surface.realComplement_immersionAt point
  let coordinates := linearizedChart immersion
  have hsource : surface.map point ∈ coordinates.source := by
    rw [linearizedChart_source]
    exact immersion.mem_codChart_source
  let center : SurfacePoint := (coordinates (surface.map point)).1
  have hcenter : coordinates (surface.map point) = (center, 0) := by
    apply Prod.ext
    · rfl
    · exact (linearizedChart_height immersion _).trans
        (definingFunction_on_surface immersion immersion.mem_domChart_source)
  obtain ⟨good, hgood, hgoodOpen, hgoodPoint⟩ :=
    mem_nhds_iff.mp (definingFunction_local_zeroSet immersion)
  have hallowedOpen : IsOpen (good ∩ (𝓡∂ 3).interior M) :=
    hgoodOpen.inter ((𝓡∂ 3).isOpen_interior (n := ∞) (by simp))
  have htargetNeighborhood := linearizedChart_target_mem_nhds immersion hinterior
  have hinverseContinuous := (linearizedChart_symm_continuousOn immersion).continuousAt
    htargetNeighborhood
  have hgoodNeighborhood : coordinates.symm ⁻¹' (good ∩ (𝓡∂ 3).interior M) ∈
      𝓝 (coordinates (surface.map point)) := by
    apply hinverseContinuous.preimage_mem_nhds
    rw [coordinates.left_inv hsource]
    exact hallowedOpen.mem_nhds ⟨hgoodPoint, hinterior⟩
  have hneighborhood : coordinates.target ∩
      coordinates.symm ⁻¹' (good ∩ (𝓡∂ 3).interior M) ∈ 𝓝 (center, 0) := by
    rw [← hcenter]
    exact inter_mem htargetNeighborhood hgoodNeighborhood
  obtain ⟨horizontal, hhorizontal, vertical, hvertical, hproduct⟩ :=
    mem_nhds_prod_iff.mp hneighborhood
  obtain ⟨horizontalRadius, hhorizontalRadius, hhorizontalBall⟩ :=
    Metric.mem_nhds_iff.mp hhorizontal
  obtain ⟨verticalRadius, hverticalRadius, hverticalBall⟩ :=
    Metric.mem_nhds_iff.mp hvertical
  let target := Metric.ball center horizontalRadius ×ˢ Ioo (-verticalRadius) verticalRadius
  have htargetOpen : IsOpen target := Metric.isOpen_ball.prod isOpen_Ioo
  have htargetSubset : target ⊆ coordinates.target ∩
      coordinates.symm ⁻¹' (good ∩ (𝓡∂ 3).interior M) := by
    apply Subset.trans _ hproduct
    apply Set.prod_mono hhorizontalBall
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hverticalBall
  let chart := restrictedLinearizedChart immersion target htargetOpen
    (htargetSubset.trans inter_subset_left)
  have hallowed {x : M} (hx : x ∈ chart.source) : x ∈ good ∩ (𝓡∂ 3).interior M := by
    have h := (htargetSubset hx.2).2
    change coordinates.symm (coordinates x) ∈ good ∩ (𝓡∂ 3).interior M at h
    rwa [coordinates.left_inv hx.1] at h
  let productChart : surface.ProductChart point := {
    chart := chart
    center := center
    horizontalRadius := horizontalRadius
    verticalRadius := verticalRadius
    horizontalRadius_pos := hhorizontalRadius
    verticalRadius_pos := hverticalRadius
    mem_source := by
      change surface.map point ∈ coordinates.source ∩ coordinates ⁻¹' target
      refine ⟨hsource, ?_⟩
      change coordinates (surface.map point) ∈ target
      rw [hcenter]
      exact ⟨Metric.mem_ball_self hhorizontalRadius,
        neg_lt_zero.mpr hverticalRadius, hverticalRadius⟩
    center_eq := hcenter
    target_eq := restrictedLinearizedChart_target immersion target htargetOpen _
    zero_set := by
      intro x hx
      exact hgood (hallowed hx).1
    height_smooth := by
      intro x hx
      apply definingFunction_smoothAt immersion
      exact linearizedChart_source immersion ▸ hx.1
    height_regular := by
      intro x hx
      apply definingFunction_regular immersion
      exact linearizedChart_source immersion ▸ hx.1
  }
  refine ⟨{
    toProductChart := productChart
    chart_smooth := ?_
    inverse_smooth := ?_
    source_interior := ?_
  }⟩
  · exact (linearizedChart_contMDiffOn immersion).mono inter_subset_left
  · exact (linearizedChart_symm_contMDiffOn immersion).mono inter_subset_left
  · intro x hx
    exact (hallowed hx).2

namespace SmoothProductChart

def spatialChart (localChart : surface.SmoothProductChart point) (reverse : Bool) :
    SmoothCoordinateChart M :=
  let linear : (SurfacePoint × ℝ) ≃L[ℝ] SpatialPoint :=
    if reverse then BoundaryModel.split.trans
      (NeumannReflection.reflection (0 : SpatialIndex)).toContinuousLinearEquiv
    else BoundaryModel.split
  {
    chart := localChart.chart.transHomeomorph linear.toHomeomorph
    chart_smooth := by
      change ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) ∞
        (linear ∘ localChart.chart) localChart.chart.source
      exact linear.contDiff.contMDiff.comp_contMDiffOn localChart.chart_smooth
    inverse_smooth := by
      change ContMDiffOn 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) ∞
        (localChart.chart.symm ∘ linear.symm) (linear.symm ⁻¹' localChart.chart.target)
      exact localChart.inverse_smooth.comp linear.symm.contDiff.contMDiff.contMDiffOn
        (fun _ hpoint => hpoint)
  }

theorem spatialChart_source (localChart : surface.SmoothProductChart point) (reverse : Bool) :
    (localChart.spatialChart reverse).chart.source = localChart.chart.source := rfl

theorem spatialChart_normal (localChart : surface.SmoothProductChart point)
    (reverse : Bool) (x : M) :
    (localChart.spatialChart reverse).chart x 0 =
      if reverse then -(localChart.chart x).2 else (localChart.chart x).2 := by
  cases reverse
  · rfl
  · change NeumannReflection.reflection (0 : SpatialIndex)
      (BoundaryModel.split (localChart.chart x)) 0 = -(localChart.chart x).2
    rw [NeumannReflection.reflection_apply_normal]
    rfl

end SmoothProductChart

theorem exists_outward_smoothCoordinateChart (surface : EmbeddedSurface M S) {region : Set M}
    (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ range surface.map)
    (point : S) (hpoint : surface.map point ∈ frontier region)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    ∃ coordinateChart : SmoothCoordinateChart M,
      surface.map point ∈ coordinateChart.chart.source ∧
      coordinateChart.chart (surface.map point) 0 = 0 ∧
      (∀ x ∈ coordinateChart.chart.source, (𝓡∂ 3).IsInteriorPoint x) ∧
      (∀ x ∈ coordinateChart.chart.source, x ∈ region ↔ coordinateChart.chart x 0 ≤ 0) ∧
      (∀ x ∈ coordinateChart.chart.source, x ∈ range surface.map ↔ coordinateChart.chart x 0 = 0) ∧
      (∀ x ∈ coordinateChart.chart.source, x ∈ frontier region ↔ coordinateChart.chart x 0 = 0) := by
  obtain ⟨localChart⟩ := surface.exists_smoothProductChart point hinterior
  have hzero (reverse : Bool) {x : M} (hx : x ∈ localChart.chart.source) :
      x ∈ range surface.map ↔ (localChart.spatialChart reverse).chart x 0 = 0 := by
    rw [SmoothProductChart.spatialChart_normal]
    cases reverse <;> simpa using (localChart.zero_set x hx).symm
  have hboundary (reverse : Bool) {x : M} (hx : x ∈ localChart.chart.source) :
      x ∈ frontier region ↔ (localChart.spatialChart reverse).chart x 0 = 0 :=
    (localChart.toProductChart.local_frontier_eq_surface hregular hfrontier hpoint hx).trans
      (hzero reverse hx)
  rcases localChart.toProductChart.region_side hregular hfrontier hpoint with hnegative | hpositive
  · refine ⟨localChart.spatialChart false, localChart.mem_source, ?_,
      localChart.source_interior, ?_, (fun _ hx => hzero false hx), (fun _ hx => hboundary false hx)⟩
    · rw [SmoothProductChart.spatialChart_normal]
      change (localChart.chart (surface.map point)).2 = 0
      exact congrArg Prod.snd localChart.center_eq
    · intro x hx
      rw [SmoothProductChart.spatialChart_normal]
      exact hnegative x hx
  · refine ⟨localChart.spatialChart true, localChart.mem_source, ?_,
      localChart.source_interior, ?_, (fun _ hx => hzero true hx), (fun _ hx => hboundary true hx)⟩
    · rw [SmoothProductChart.spatialChart_normal]
      change -(localChart.chart (surface.map point)).2 = 0
      rw [localChart.center_eq]
      simp
    · intro x hx
      rw [SmoothProductChart.spatialChart_normal]
      change x ∈ region ↔ -(localChart.chart x).2 ≤ 0
      simpa only [neg_nonpos] using hpositive x hx

end

end JSPPenrose.EmbeddedSurface
