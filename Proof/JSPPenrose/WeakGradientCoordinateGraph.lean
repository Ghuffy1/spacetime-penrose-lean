module

public import JSPPenrose.CorrectedWeakSubsolution

/-! The original scalar and its actual L2 weak gradient determine the coordinate W12 graph. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace JSPPenrose

noncomputable section

open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open EllipticPdes EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans

theorem exists_coordinate_graph_of_weak_gradient
    {dimension : ℕ} {region : Set (EuclideanSpace ℝ (Fin dimension))}
    (hregion : IsOpen region)
    (value : EuclideanSpace ℝ (Fin dimension) → ℝ)
    (gradientField : EuclideanSpace ℝ (Fin dimension) → EuclideanSpace ℝ (Fin dimension))
    (hweak : HasWeakFDerivOn ⟨region, hregion⟩ value
      (fun point => innerSL ℝ (gradientField point)) volume)
    (hvalue : MemLp value 2 (volume.restrict region))
    (hgradient : MemLp gradientField 2 (volume.restrict region)) :
    ∃ graph : H1amb region, graph ∈ W12 region ∧
      ((graph 0 : EuclideanSpace ℝ (Fin dimension) → ℝ) =ᵐ[volume.restrict region] value) ∧
      (vectorOfClasses (fun index => graph index.succ) =ᵐ[volume.restrict region] gradientField) := by
  let general := H1Graph.mk (hvalue.toLp value) (hgradient.toLp gradientField)
  have hgeneral : general ∈ H1Graph.W12 volume region := by
    apply (H1Graph.mem_W12_iff_hasWeakFDerivOn hregion general).mpr
    apply hweak.congr_ae
    · exact hvalue.coeFn_toLp.symm
    · filter_upwards [hgradient.coeFn_toLp] with point hpoint
      change innerSL ℝ (gradientField point) = innerSL ℝ ((hgradient.toLp gradientField) point)
      rw [hpoint]
  let graph := H1Graph.h1Equiv region general
  have hgraph : graph ∈ W12 region := (H1Graph.h1Equiv_mem_W12_iff general).mpr hgeneral
  have hvector : vectorOfClasses (fun index => graph index.succ) = H1Graph.gradL general := by
    have h := congrArg H1Graph.gradL ((H1Graph.h1Equiv region).symm_apply_apply general)
    simpa only [H1Graph.h1Equiv_symm_apply, H1Graph.gradL_mk, vectorOfClasses, graph] using h
  refine ⟨graph, hgraph, ?_, ?_⟩
  · exact hvalue.coeFn_toLp
  · rw [hvector]
    exact hgradient.coeFn_toLp

end

end JSPPenrose
