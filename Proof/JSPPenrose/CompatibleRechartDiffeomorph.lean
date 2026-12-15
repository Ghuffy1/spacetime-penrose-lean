module

public import JSPPenrose.CompatibleModelRechart

/-!
The identity map is a smooth diffeomorphism between the original atlas
and its compatible model-space rechart.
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
  [ChartedSpace H N]

theorem extChartAt_symm_apply (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (center : N) {coordinate : E} (hcoordinate : coordinate ∈ range I) :
    letI : ChartedSpace H' N := chartedSpace equivalence N
    (extChartAt J center).symm coordinate = (extChartAt I center).symm coordinate := by
  letI : ChartedSpace H' N := chartedSpace equivalence N
  exact extended_rechart_symm_apply equivalence hmodel (chartAt H center) hcoordinate

theorem extended_rechart_target (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point)
    (chart : OpenPartialHomeomorph N H) :
    ((rechart equivalence chart).extend J).target = (chart.extend I).target := by
  rw [OpenPartialHomeomorph.extend_target', OpenPartialHomeomorph.extend_target', rechart_target]
  ext coordinate
  constructor
  · rintro ⟨point, hpoint, hvalue⟩
    refine ⟨equivalence.symm point, hpoint, ?_⟩
    have hequality : J point = I (equivalence.symm point) := by
      simpa using hmodel (equivalence.symm point)
    exact hequality.symm.trans hvalue
  · rintro ⟨point, hpoint, hvalue⟩
    exact ⟨equivalence point, by simpa using hpoint, (hmodel point).trans hvalue⟩

theorem extChartAt_target_eq (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point) (center : N) :
    letI : ChartedSpace H' N := chartedSpace equivalence N
    (extChartAt J center).target = (extChartAt I center).target := by
  letI : ChartedSpace H' N := chartedSpace equivalence N
  exact extended_rechart_target equivalence hmodel (chartAt H center)

def identityDiffeomorph (equivalence : H ≃ₜ H')
    (hmodel : ∀ point, J (equivalence point) = I point) (n : ℕ∞ω) :
    letI : ChartedSpace H' N := chartedSpace equivalence N
    N ≃ₘ^n⟮I, J⟯ N := by
  letI : ChartedSpace H' N := chartedSpace equivalence N
  refine { toEquiv := Equiv.refl N, contMDiff_toFun := ?_, contMDiff_invFun := ?_ }
  · intro point
    apply contMDiffAt_iff.mpr
    refine ⟨continuousAt_id, ?_⟩
    apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
    · have htarget : (extChartAt I point).target ∈ 𝓝[range I] (extChartAt I point point) :=
        (chartAt H point).extend_target_mem_nhdsWithin (mem_chart_source H point)
      filter_upwards [htarget] with coordinate hcoordinate
      change extChartAt J point ((extChartAt I point).symm coordinate) = coordinate
      rw [CompatibleModelRechart.extChartAt_apply equivalence hmodel]
      exact (extChartAt I point).right_inv hcoordinate
    · exact mem_range_self (chartAt H point point)
  · intro point
    apply contMDiffAt_iff.mpr
    refine ⟨continuousAt_id, ?_⟩
    apply contDiffWithinAt_id.congr_of_eventuallyEq_of_mem
    · have htarget : (extChartAt J point).target ∈ 𝓝[range J] (extChartAt J point point) :=
        (chartAt H' point).extend_target_mem_nhdsWithin (mem_chart_source H' point)
      filter_upwards [htarget] with coordinate hcoordinate
      change extChartAt I point ((extChartAt J point).symm coordinate) = coordinate
      have hcoordinateOld : coordinate ∈ (extChartAt I point).target := by
        rwa [extChartAt_target_eq equivalence hmodel point] at hcoordinate
      rw [extChartAt_symm_apply equivalence hmodel point ((chartAt H point).extend_target_subset_range
        hcoordinateOld)]
      exact (extChartAt I point).right_inv hcoordinateOld
    · exact mem_range_self (chartAt H' point point)

end

end JSPPenrose.CompatibleModelRechart
