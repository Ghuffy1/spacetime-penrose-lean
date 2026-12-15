module

public import JSPPenrose.ProductHalfSpaceModel
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
Recharting by a homeomorphism between compatible model spaces preserves
the actual extended coordinate maps and their smooth transitions.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.CompatibleModelRechart

noncomputable section

open Filter Function Manifold Set
open scoped ContDiff Manifold Topology

variable {E H H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E H'}

def rechart (equivalence : H ≃ₜ H') (chart : OpenPartialHomeomorph N H) :
    OpenPartialHomeomorph N H' := chart.trans equivalence.toOpenPartialHomeomorph

def chartedSpace (equivalence : H ≃ₜ H') (N : Type*) [TopologicalSpace N]
    [ChartedSpace H N] : ChartedSpace H' N where
  atlas := rechart equivalence '' atlas H N
  chartAt point := rechart equivalence (chartAt H point)
  mem_chart_source point := by
    simpa [rechart, OpenPartialHomeomorph.trans_source] using mem_chart_source H point
  chart_mem_atlas point := ⟨chartAt H point, chart_mem_atlas H point, rfl⟩

theorem model_range_eq (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point) : range J = range I := by
  ext coordinate
  constructor
  · rintro ⟨point, rfl⟩
    refine ⟨equivalence.symm point, ?_⟩
    simpa using (hmodel (equivalence.symm point)).symm
  · rintro ⟨point, rfl⟩
    exact ⟨equivalence point, hmodel point⟩

theorem model_symm_eq (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    {coordinate : E} (hcoordinate : coordinate ∈ range I) :
    equivalence (I.symm coordinate) = J.symm coordinate := by
  apply J.injective
  rw [hmodel, I.right_inv hcoordinate,
    J.right_inv (by rwa [model_range_eq equivalence hmodel])]

theorem rechart_source (equivalence : H ≃ₜ H') (chart : OpenPartialHomeomorph N H) :
    (rechart equivalence chart).source = chart.source := by
  simp [rechart, OpenPartialHomeomorph.trans_source]

theorem rechart_target (equivalence : H ≃ₜ H') (chart : OpenPartialHomeomorph N H) :
    (rechart equivalence chart).target = equivalence.symm ⁻¹' chart.target := by
  simp [rechart, OpenPartialHomeomorph.trans_target]

theorem extended_rechart_apply (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (chart : OpenPartialHomeomorph N H) (point : N) :
    (rechart equivalence chart).extend J point = chart.extend I point :=
  hmodel (chart point)

theorem extended_rechart_symm_apply (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (chart : OpenPartialHomeomorph N H) {coordinate : E}
    (hcoordinate : coordinate ∈ range I) :
    ((rechart equivalence chart).extend J).symm coordinate = (chart.extend I).symm coordinate := by
  change chart.symm (equivalence.symm (J.symm coordinate)) = chart.symm (I.symm coordinate)
  rw [← model_symm_eq equivalence hmodel hcoordinate, equivalence.symm_apply_apply]

theorem transition_domain_eq (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (first second : OpenPartialHomeomorph N H) :
    J.symm ⁻¹' ((rechart equivalence first).symm.trans (rechart equivalence second)).source ∩ range J =
      I.symm ⁻¹' (first.symm.trans second).source ∩ range I := by
  ext coordinate
  rw [model_range_eq equivalence hmodel]
  by_cases hcoordinate : coordinate ∈ range I
  · have hsymm := model_symm_eq equivalence hmodel hcoordinate
    simp only [mem_inter_iff, hcoordinate, and_true]
    change (J.symm coordinate ∈ (rechart equivalence first).target ∧
        (rechart equivalence first).symm (J.symm coordinate) ∈ (rechart equivalence second).source) ↔
      (I.symm coordinate ∈ first.target ∧ first.symm (I.symm coordinate) ∈ second.source)
    rw [rechart_target, rechart_source]
    change (equivalence.symm (J.symm coordinate) ∈ first.target ∧
        first.symm (equivalence.symm (J.symm coordinate)) ∈ second.source) ↔ _
    rw [← hsymm, equivalence.symm_apply_apply]
  · simp only [mem_inter_iff, hcoordinate, and_false]

theorem transition_apply (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (first second : OpenPartialHomeomorph N H) {coordinate : E}
    (hcoordinate : coordinate ∈ range I) :
    (J ∘ ((rechart equivalence first).symm.trans (rechart equivalence second)) ∘ J.symm) coordinate =
      (I ∘ (first.symm.trans second) ∘ I.symm) coordinate := by
  change J (equivalence (second (first.symm (equivalence.symm (J.symm coordinate))))) =
    I (second (first.symm (I.symm coordinate)))
  rw [hmodel, ← model_symm_eq equivalence hmodel hcoordinate, equivalence.symm_apply_apply]

theorem isManifold (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (n : ℕ∞ω) [ChartedSpace H N] [IsManifold I n N] :
    letI : ChartedSpace H' N := chartedSpace equivalence N
    IsManifold J n N := by
  letI : ChartedSpace H' N := chartedSpace equivalence N
  apply isManifold_of_contDiffOn J n N
  rintro first second ⟨firstOld, hfirst, rfl⟩ ⟨secondOld, hsecond, rfl⟩
  have hsmooth := ((contDiffGroupoid n I).compatible hfirst hsecond).1
  rw [transition_domain_eq equivalence hmodel]
  apply hsmooth.congr
  intro coordinate hcoordinate
  exact transition_apply equivalence hmodel firstOld secondOld hcoordinate.2

theorem extChartAt_apply (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    [ChartedSpace H N] (center point : N) :
    letI : ChartedSpace H' N := chartedSpace equivalence N
    extChartAt J center point = extChartAt I center point := by
  letI : ChartedSpace H' N := chartedSpace equivalence N
  exact extended_rechart_apply equivalence hmodel (chartAt H center) point

end

end JSPPenrose.CompatibleModelRechart
