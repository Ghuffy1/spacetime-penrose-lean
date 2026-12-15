module

public import JSPPenrose.SurfaceRegionSide
public import JSPPenrose.EnclosureSides

/-!
Closed unions of components of a represented surface inherit its smooth
surface structure. This constructs the active frontier of a regular region.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceChartTransport

noncomputable section

open Manifold Set
open scoped Topology ContDiff Manifold

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace SurfacePoint Y]

@[instance_reducible] def chartedSpace (equivalence : X ≃ₜ Y) : ChartedSpace SurfacePoint X where
  atlas := equivalence.transOpenPartialHomeomorph '' atlas SurfacePoint Y
  chartAt point := equivalence.transOpenPartialHomeomorph (chartAt SurfacePoint (equivalence point))
  mem_chart_source point := mem_chart_source SurfacePoint (equivalence point)
  chart_mem_atlas point := ⟨chartAt SurfacePoint (equivalence point), chart_mem_atlas _ _, rfl⟩

theorem isManifold (equivalence : X ≃ₜ Y) [IsManifold (𝓡 2) ∞ Y] :
    @IsManifold ℝ _ SurfacePoint _ _ SurfacePoint _ (𝓡 2) ∞ X _
      (chartedSpace equivalence) := by
  let := chartedSpace equivalence
  refine { compatible := ?_ }
  rintro first second ⟨originalFirst, hfirst, rfl⟩ ⟨originalSecond, hsecond, rfl⟩
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact StructureGroupoid.compatible (contDiffGroupoid ∞ (𝓡 2)) hfirst hsecond

theorem mem_maximalAtlas (equivalence : X ≃ₜ Y) [IsManifold (𝓡 2) ∞ Y]
    {chart : OpenPartialHomeomorph Y SurfacePoint}
    (hchart : chart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ Y) :
    letI := chartedSpace equivalence
    equivalence.transOpenPartialHomeomorph chart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X := by
  let := chartedSpace equivalence
  intro other hother
  obtain ⟨original, horiginal, rfl⟩ := hother
  simp only [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact hchart original horiginal

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 2) ∞ Y]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem immersion (equivalence : X ≃ₜ Y) {function : Y → M}
    (hfunction : IsImmersion (𝓡 2) (𝓡∂ 3) ∞ function) :
    letI := chartedSpace equivalence
    IsImmersion (𝓡 2) (𝓡∂ 3) ∞ (function ∘ equivalence) := by
  let := chartedSpace equivalence
  apply IsImmersionOfComplement.isImmersion (F := hfunction.complement)
  intro point
  let original := hfunction.isImmersionOfComplement_complement (equivalence point)
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (original.continuousAt.comp equivalence.continuous.continuousAt) original.equiv
    (equivalence.transOpenPartialHomeomorph original.domChart) original.codChart
    original.mem_domChart_source original.mem_codChart_source
    (mem_maximalAtlas equivalence original.domChart_mem_maximalAtlas)
    original.codChart_mem_maximalAtlas
  intro coordinate hcoordinate
  have htarget : coordinate ∈ (original.domChart.extend (𝓡 2)).target := by
    simpa [OpenPartialHomeomorph.extend, Homeomorph.transOpenPartialHomeomorph_eq_trans,
      PartialEquiv.trans_target] using hcoordinate
  simpa [OpenPartialHomeomorph.extend, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    Function.comp_def] using original.writtenInCharts htarget

end

end JSPPenrose.SurfaceChartTransport

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Manifold Set TopologicalSpace
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem restriction_isImmersion (surface : EmbeddedSurface M S) (domain : Opens S) :
    IsImmersion (𝓡 2) (𝓡∂ 3) ∞ (fun point : domain => surface.map point) := by
  apply IsImmersionOfComplement.isImmersion (F := surface.smoothEmbedding.isImmersion.complement)
  intro point
  let original := surface.smoothEmbedding.isImmersion.isImmersionOfComplement_complement point.val
  let chart := original.domChart.subtypeRestr (s := domain) ⟨point⟩
  have hchart : chart ∈ IsManifold.maximalAtlas (𝓡 2) ∞ domain := by
    intro other hother
    obtain ⟨otherPoint, rfl⟩ := Opens.chart_eq ⟨point⟩ hother
    let groupoid := contDiffGroupoid ∞ (𝓡 2)
    have hforward := (original.domChart_mem_maximalAtlas
      (chartAt SurfacePoint (otherPoint : S)) (chart_mem_atlas _ _)).1
    have hbackward := (original.domChart_mem_maximalAtlas
      (chartAt SurfacePoint (otherPoint : S)) (chart_mem_atlas _ _)).2
    constructor
    · exact groupoid.mem_of_eqOnSource
        (closedUnderRestriction' hforward (original.domChart.isOpen_inter_preimage_symm domain.2))
        (original.domChart.subtypeRestr_symm_trans_subtypeRestr ⟨point⟩ _)
    · exact groupoid.mem_of_eqOnSource
        (closedUnderRestriction' hbackward
          ((chartAt SurfacePoint (otherPoint : S)).isOpen_inter_preimage_symm domain.2))
        ((chartAt SurfacePoint (otherPoint : S)).subtypeRestr_symm_trans_subtypeRestr ⟨point⟩ _)
  apply IsImmersionAtOfComplement.mk_of_continuousAt
    (original.continuousAt.comp continuous_subtype_val.continuousAt)
    original.equiv chart original.codChart
    (by simpa only [chart, OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage] using
      original.mem_domChart_source)
    original.mem_codChart_source hchart original.codChart_mem_maximalAtlas
  intro coordinate hcoordinate
  have hchartTarget : coordinate ∈ chart.target := by
    simpa only [mfld_simps] using hcoordinate
  have htarget : coordinate ∈ (original.domChart.extend (𝓡 2)).target := by
    simpa only [mfld_simps] using original.domChart.subtypeRestr_target_subset ⟨point⟩ hchartTarget
  have hinverse : ((chart.extend (𝓡 2)).symm coordinate).val =
      (original.domChart.extend (𝓡 2)).symm coordinate := by
    simpa only [mfld_simps, chart, Function.comp_apply] using
      original.domChart.subtypeRestr_symm_apply ⟨point⟩ hchartTarget
  change (original.codChart.extend (𝓡∂ 3))
    (surface.map ((chart.extend (𝓡 2)).symm coordinate).val) = original.equiv (coordinate, 0)
  rw [hinverse]
  exact original.writtenInCharts htarget

end

end JSPPenrose.EmbeddedSurface

namespace JSPPenrose.ClosedSurface

noncomputable section

open Manifold Set TopologicalSpace
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def restrictionHomeomorph (surface : ClosedSurface M) (subset : Set M)
    (hsubset : subset ⊆ surface.carrier) (hopen : IsOpen (Subtype.val ⁻¹' subset : Set surface.carrier)) :
    subset ≃ₜ (⟨Subtype.val ⁻¹' subset, hopen⟩ : Opens surface.carrier) where
  toFun point := ⟨⟨point.val, hsubset point.property⟩, point.property⟩
  invFun point := ⟨point.val.val, point.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def restrict (surface : ClosedSurface M) (subset : Set M)
    (hsubset : subset ⊆ surface.carrier) (hopen : IsOpen (Subtype.val ⁻¹' subset : Set surface.carrier))
    (hclosed : IsClosed subset) : ClosedSurface M := by
  let domain : Opens surface.carrier := ⟨Subtype.val ⁻¹' subset, hopen⟩
  let equivalence := surface.restrictionHomeomorph subset hsubset hopen
  letI := SurfaceChartTransport.chartedSpace equivalence
  letI := SurfaceChartTransport.isManifold equivalence
  exact {
    carrier := subset
    smoothEmbedding := ⟨SurfaceChartTransport.immersion equivalence
      (surface.embedded.restriction_isImmersion domain), Topology.IsEmbedding.subtypeVal⟩
    isCompact := surface.isCompact.of_isClosed_subset hclosed hsubset
  }

theorem restrict_carrier (surface : ClosedSurface M) (subset : Set M)
    (hsubset : subset ⊆ surface.carrier) (hopen : IsOpen (Subtype.val ⁻¹' subset : Set surface.carrier))
    (hclosed : IsClosed subset) :
    (surface.restrict subset hsubset hopen hclosed).carrier = subset := rfl

def activeFrontier (surface : ClosedSurface M) (region : Set M)
    (hregular : closure (interior region) = region) (hfrontier : frontier region ⊆ surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) : ClosedSurface M :=
  surface.restrict (frontier region) hfrontier
    (surface.embedded.isOpen_frontier_preimage hregular
      (by simpa only [surface.range_embedded] using hfrontier) hinterior) isClosed_frontier

theorem activeFrontier_carrier (surface : ClosedSurface M) (region : Set M)
    (hregular : closure (interior region) = region) (hfrontier : frontier region ⊆ surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (surface.activeFrontier region hregular hfrontier hinterior).carrier = frontier region := rfl

theorem activeFrontier_area_le [T2Space M] (surface : ClosedSurface M) (data : SmoothInitialData M)
    (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (surface.activeFrontier region hregular hfrontier hinterior).area data ≤ surface.area data :=
  (surface.activeFrontier region hregular hfrontier hinterior).area_mono surface data hfrontier

theorem activeFrontier_realArea_le [T2Space M] (surface : ClosedSurface M)
    (data : SmoothInitialData M) (region : Set M) (hregular : closure (interior region) = region)
    (hfrontier : frontier region ⊆ surface.carrier)
    (hinterior : ∀ point : surface.carrier, (𝓡∂ 3).IsInteriorPoint (point : M)) :
    (surface.activeFrontier region hregular hfrontier hinterior).realArea data ≤ surface.realArea data :=
  (surface.activeFrontier region hregular hfrontier hinterior).realArea_mono surface data hfrontier

end

end JSPPenrose.ClosedSurface
