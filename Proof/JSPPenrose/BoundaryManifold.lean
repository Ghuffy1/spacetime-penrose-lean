module

public import JSPPenrose.BoundaryChart
public import JSPPenrose.EnclosingSurface
public import JSPPenrose.SurfaceComponents

/-!
The smooth surface structure on the original manifold boundary and its
inclusion as a closed surface. This supplies an enclosing competitor.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace BoundaryPoint

instance : ChartedSpace SurfacePoint (BoundaryPoint M) := chartedSpace

theorem transition_smooth (first second : BoundaryPoint M) :
    ContDiffOn ℝ ∞ (chart second ∘ (chart first).symm)
      ((chart first).target ∩ (chart first).symm ⁻¹' (chart second).source) := by
  let domain := (chart first).target ∩ (chart first).symm ⁻¹' (chart second).source
  have hinverse : ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞
      ((chartAt (EuclideanHalfSpace 3) first.val).symm ∘ BoundaryModel.halfSpaceInclusion) domain :=
    (contMDiffOn_chart_symm (I := 𝓡∂ 3) (x := first.val)).comp
      BoundaryModel.halfSpaceInclusion_smooth.contMDiffOn (fun _ hpoint => hpoint.1)
  have hforward : ContMDiffOn (𝓡 2) (𝓡∂ 3) ∞
      (chartAt (EuclideanHalfSpace 3) second.val ∘
        ((chartAt (EuclideanHalfSpace 3) first.val).symm ∘ BoundaryModel.halfSpaceInclusion)) domain := by
    apply (contMDiffOn_chart (I := 𝓡∂ 3) (x := second.val)).comp hinverse
    intro point hpoint
    change (chartAt (EuclideanHalfSpace 3) first.val).symm
      (BoundaryModel.halfSpaceInclusion point) ∈ (chartAt (EuclideanHalfSpace 3) second.val).source
    rw [← chart_symm_apply first hpoint.1]
    exact hpoint.2
  have hcoordinates := BoundaryModel.projection.contDiff.contMDiff.comp_contMDiffOn
    ((𝓡∂ 3).contMDiff.comp_contMDiffOn hforward)
  rw [contMDiffOn_iff_contDiffOn] at hcoordinates
  apply hcoordinates.congr
  intro point hpoint
  simp only [Function.comp_apply, chart_apply]
  rw [chart_symm_apply first hpoint.1]
  rfl

instance : IsManifold (𝓡 2) ∞ (BoundaryPoint M) := by
  apply isManifold_of_contDiffOn (𝓡 2) ∞ (BoundaryPoint M)
  rintro first second ⟨p, rfl⟩ ⟨q, rfl⟩
  simpa only [mfld_simps] using transition_smooth p q

theorem inclusion_isImmersion :
    IsImmersion (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : BoundaryPoint M → M) := by
  apply IsImmersionOfComplement.isImmersion (F := ℝ)
  intro point
  apply IsImmersionAtOfComplement.mk_of_continuousAt_of_extChartAt
    continuous_subtype_val.continuousAt BoundaryModel.split
  intro coordinate hcoordinate
  have hchart : chartAt SurfacePoint point = chart point := rfl
  have htarget : coordinate ∈ (chart point).target := by
    simpa only [extChartAt_target, mfld_simps, hchart] using hcoordinate
  change (𝓡∂ 3) (chartAt (EuclideanHalfSpace 3) point.val ((chart point).symm coordinate).val) = _
  rw [chart_symm_apply point htarget,
    (chartAt (EuclideanHalfSpace 3) point.val).right_inv htarget]
  rfl

theorem inclusion_isSmoothEmbedding :
    IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : BoundaryPoint M → M) :=
  ⟨inclusion_isImmersion, Topology.IsEmbedding.subtypeVal⟩

end BoundaryPoint

namespace SmoothInitialData

def boundarySurface (data : SmoothInitialData M) : ClosedSurface M where
  carrier := (𝓡∂ 3).boundary M
  smoothEmbedding := BoundaryPoint.inclusion_isSmoothEmbedding
  isCompact := data.compact_boundary

theorem boundarySurface_carrier (data : SmoothInitialData M) :
    data.boundarySurface.carrier = (𝓡∂ 3).boundary M := rfl

theorem boundary_finitelyManyComponents (data : SmoothInitialData M) :
    Finite (ConnectedComponents (BoundaryPoint M)) :=
  data.boundarySurface.finite_connectedComponents

theorem boundarySurface_encloses [T2Space M] (data : SmoothInitialData M) :
    data.boundarySurface.Encloses ((𝓡∂ 3).boundary M) :=
  data.boundarySurface.encloses_of_boundary_eq

theorem enclosingSurfaces_nonempty [T2Space M] (data : SmoothInitialData M) :
    data.enclosingSurfaces.Nonempty := ⟨data.boundarySurface, data.boundarySurface_encloses⟩

theorem minimumEnclosingArea_nonneg_of_geometry [T2Space M] (data : SmoothInitialData M) :
    0 ≤ data.minimumEnclosingArea :=
  data.minimumEnclosingArea_nonneg data.enclosingSurfaces_nonempty

theorem minimumEnclosingArea_le_boundary [T2Space M] (data : SmoothInitialData M) :
    data.minimumEnclosingArea ≤ data.boundarySurface.realArea data :=
  data.minimumEnclosingArea_le data.boundarySurface data.boundarySurface_encloses

theorem exists_areaMinimizingSequence_of_geometry [T2Space M] (data : SmoothInitialData M) :
    ∃ surfaces : ℕ → ClosedSurface M,
      (∀ n, surfaces n ∈ data.enclosingSurfaces) ∧
      Antitone (fun n => (surfaces n).realArea data) ∧
      Tendsto (fun n => (surfaces n).realArea data) atTop (𝓝 data.minimumEnclosingArea) :=
  data.exists_areaMinimizingSequence data.enclosingSurfaces_nonempty

end SmoothInitialData

end

end JSPPenrose
