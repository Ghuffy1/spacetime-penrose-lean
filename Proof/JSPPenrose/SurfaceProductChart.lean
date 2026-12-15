module

public import JSPPenrose.SurfaceDefiningFunction
public import JSPPenrose.LocalRegionSide

/-!
Product-coordinate neighborhoods of an embedded surface away from the
original manifold boundary.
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

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem maximalChart_interiorTarget (chart : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    (hchart : chart ∈ IsManifold.maximalAtlas (𝓡∂ 3) ∞ M) {point : M}
    (hsource : point ∈ chart.source) (hinterior : (𝓡∂ 3).IsInteriorPoint point) :
    chart.extend (𝓡∂ 3) point ∈ interior (chart.extend (𝓡∂ 3)).target := by
  have hdifferentiable : chart.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hchart).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hchart).mdifferentiableOn (by simp)⟩
  have himage := (hdifferentiable.mdifferentiableAt hsource).isInteriorPoint_of_surjective_mfderiv
    (hdifferentiable.mfderiv_surjective hsource) hinterior
  have hmodel : (𝓡∂ 3) (chart point) ∈ interior (range (𝓡∂ 3)) := by
    simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_eq] using himage
  exact chart.mem_interior_extend_target (chart.map_source hsource) hmodel

variable {surface : EmbeddedSurface M S} {point : S}

def linearizedChart
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    PartialEquiv M (SurfacePoint × ℝ) :=
  (immersion.codChart.extend (𝓡∂ 3)).trans immersion.equiv.symm.toHomeomorph.toPartialEquiv

theorem linearizedChart_apply
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) (x : M) :
    linearizedChart immersion x = immersion.equiv.symm (immersion.codChart.extend (𝓡∂ 3) x) := rfl

theorem linearizedChart_symm_apply
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (coordinate : SurfacePoint × ℝ) :
    (linearizedChart immersion).symm coordinate =
      (immersion.codChart.extend (𝓡∂ 3)).symm (immersion.equiv coordinate) := rfl

theorem linearizedChart_source
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    (linearizedChart immersion).source = immersion.codChart.source := by
  simp [linearizedChart, PartialEquiv.trans_source]

theorem linearizedChart_target
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    (linearizedChart immersion).target = immersion.equiv ⁻¹' (immersion.codChart.extend (𝓡∂ 3)).target := by
  simp [linearizedChart, PartialEquiv.trans_target]

theorem linearizedChart_continuousOn
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    ContinuousOn (linearizedChart immersion) (linearizedChart immersion).source := by
  rw [linearizedChart_source]
  change ContinuousOn (immersion.equiv.symm ∘ (immersion.codChart.extend (𝓡∂ 3))) _
  exact immersion.equiv.symm.continuous.comp_continuousOn
    (by simpa only [OpenPartialHomeomorph.extend_source] using
      immersion.codChart.continuousOn_extend (I := 𝓡∂ 3))

theorem linearizedChart_symm_continuousOn
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) :
    ContinuousOn (linearizedChart immersion).symm (linearizedChart immersion).target := by
  change ContinuousOn ((immersion.codChart.extend (𝓡∂ 3)).symm ∘ immersion.equiv) _
  apply (immersion.codChart.continuousOn_extend_symm (I := 𝓡∂ 3)).comp
    immersion.equiv.continuous.continuousOn
  intro coordinate hcoordinate
  rwa [linearizedChart_target] at hcoordinate

theorem linearizedChart_height
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point) (x : M) :
    (linearizedChart immersion x).2 = definingFunction immersion x := rfl

theorem linearizedChart_target_mem_nhds
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    (linearizedChart immersion).target ∈ 𝓝 (linearizedChart immersion (surface.map point)) := by
  rw [linearizedChart_target]
  apply immersion.equiv.continuous.continuousAt.preimage_mem_nhds
  rw [show immersion.equiv (linearizedChart immersion (surface.map point)) =
      immersion.codChart.extend (𝓡∂ 3) (surface.map point) from
    immersion.equiv.apply_symm_apply _]
  exact mem_interior_iff_mem_nhds.mp
    (maximalChart_interiorTarget immersion.codChart immersion.codChart_mem_maximalAtlas
      immersion.mem_codChart_source hinterior)

def restrictedLinearizedChart
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (target : Set (SurfacePoint × ℝ)) (hopen : IsOpen target)
    (hsubset : target ⊆ (linearizedChart immersion).target) :
    OpenPartialHomeomorph M (SurfacePoint × ℝ) where
  toPartialEquiv := ((linearizedChart immersion).symm.restr target).symm
  open_source := by
    change IsOpen ((linearizedChart immersion).source ∩ (linearizedChart immersion) ⁻¹' target)
    apply (linearizedChart_continuousOn immersion).isOpen_inter_preimage
    · rw [linearizedChart_source]
      exact immersion.codChart.open_source
    · exact hopen
  open_target := by
    change IsOpen ((linearizedChart immersion).target ∩ target)
    rwa [inter_eq_right.mpr hsubset]
  continuousOn_toFun := by
    change ContinuousOn (linearizedChart immersion)
      ((linearizedChart immersion).source ∩ (linearizedChart immersion) ⁻¹' target)
    exact (linearizedChart_continuousOn immersion).mono inter_subset_left
  continuousOn_invFun := by
    change ContinuousOn (linearizedChart immersion).symm ((linearizedChart immersion).target ∩ target)
    exact (linearizedChart_symm_continuousOn immersion).mono inter_subset_left

theorem restrictedLinearizedChart_source
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (target : Set (SurfacePoint × ℝ)) (hopen : IsOpen target)
    (hsubset : target ⊆ (linearizedChart immersion).target) :
    (restrictedLinearizedChart immersion target hopen hsubset).source =
      (linearizedChart immersion).source ∩ (linearizedChart immersion) ⁻¹' target := rfl

theorem restrictedLinearizedChart_target
    (immersion : Manifold.IsImmersionAtOfComplement ℝ (𝓡 2) (𝓡∂ 3) ∞ surface.map point)
    (target : Set (SurfacePoint × ℝ)) (hopen : IsOpen target)
    (hsubset : target ⊆ (linearizedChart immersion).target) :
    (restrictedLinearizedChart immersion target hopen hsubset).target = target :=
  inter_eq_right.mpr hsubset

structure ProductChart (surface : EmbeddedSurface M S) (point : S) where
  chart : OpenPartialHomeomorph M (SurfacePoint × ℝ)
  center : SurfacePoint
  horizontalRadius : ℝ
  verticalRadius : ℝ
  horizontalRadius_pos : 0 < horizontalRadius
  verticalRadius_pos : 0 < verticalRadius
  mem_source : surface.map point ∈ chart.source
  center_eq : chart (surface.map point) = (center, 0)
  target_eq : chart.target = Metric.ball center horizontalRadius ×ˢ Ioo (-verticalRadius) verticalRadius
  zero_set : ∀ x ∈ chart.source, (chart x).2 = 0 ↔ x ∈ range surface.map
  height_smooth : ∀ x ∈ chart.source,
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun y => (chart y).2) x
  height_regular : ∀ x ∈ chart.source, mvfderiv (I := 𝓡∂ 3) (fun y => (chart y).2) x ≠ 0

theorem exists_productChart (surface : EmbeddedSurface M S) (point : S)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) :
    Nonempty (surface.ProductChart point) := by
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
  have htargetNeighborhood := linearizedChart_target_mem_nhds immersion hinterior
  have hinverseContinuous := (linearizedChart_symm_continuousOn immersion).continuousAt
    htargetNeighborhood
  have hgoodNeighborhood : coordinates.symm ⁻¹' good ∈ 𝓝 (coordinates (surface.map point)) := by
    apply hinverseContinuous.preimage_mem_nhds
    rw [coordinates.left_inv hsource]
    exact hgoodOpen.mem_nhds hgoodPoint
  have hneighborhood : coordinates.target ∩ coordinates.symm ⁻¹' good ∈ 𝓝 (center, 0) := by
    rw [← hcenter]
    exact inter_mem htargetNeighborhood hgoodNeighborhood
  obtain ⟨horizontal, hhorizontal, vertical, hvertical, hproduct⟩ :=
    mem_nhds_prod_iff.mp hneighborhood
  obtain ⟨horizontalRadius, hhorizontalRadius, hhorizontalBall⟩ := Metric.mem_nhds_iff.mp hhorizontal
  obtain ⟨verticalRadius, hverticalRadius, hverticalBall⟩ := Metric.mem_nhds_iff.mp hvertical
  let target := Metric.ball center horizontalRadius ×ˢ Ioo (-verticalRadius) verticalRadius
  have htargetOpen : IsOpen target := Metric.isOpen_ball.prod isOpen_Ioo
  have htargetSubset : target ⊆ coordinates.target ∩ coordinates.symm ⁻¹' good := by
    apply Subset.trans _ hproduct
    apply Set.prod_mono hhorizontalBall
    simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using hverticalBall
  let chart := restrictedLinearizedChart immersion target htargetOpen
    (htargetSubset.trans inter_subset_left)
  refine ⟨{
    chart := chart
    center := center
    horizontalRadius := horizontalRadius
    verticalRadius := verticalRadius
    horizontalRadius_pos := hhorizontalRadius
    verticalRadius_pos := hverticalRadius
    mem_source := ?_
    center_eq := hcenter
    target_eq := restrictedLinearizedChart_target immersion target htargetOpen _
    zero_set := ?_
    height_smooth := ?_
    height_regular := ?_
  }⟩
  · change surface.map point ∈ coordinates.source ∩ coordinates ⁻¹' target
    refine ⟨hsource, ?_⟩
    change coordinates (surface.map point) ∈ target
    rw [hcenter]
    exact ⟨Metric.mem_ball_self hhorizontalRadius, neg_lt_zero.mpr hverticalRadius, hverticalRadius⟩
  · intro x hx
    have hxsource : x ∈ coordinates.source := hx.1
    have hxgood : x ∈ good := by
      have h := (htargetSubset hx.2).2
      change coordinates.symm (coordinates x) ∈ good at h
      rwa [coordinates.left_inv hxsource] at h
    exact hgood hxgood
  · intro x hx
    apply definingFunction_smoothAt immersion
    exact linearizedChart_source immersion ▸ hx.1
  · intro x hx
    apply definingFunction_regular immersion
    exact linearizedChart_source immersion ▸ hx.1

end

end JSPPenrose.EmbeddedSurface
