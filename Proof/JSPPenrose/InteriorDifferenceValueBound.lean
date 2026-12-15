module

public import JSPPenrose.InteriorDifferenceGraph
public import JSPPenrose.NonlinearEvansLocalization

/-!
An interior difference quotient has an L2 value bound independent of
its step. A fixed compactly supported localization supplies the whole
space weak derivative and agrees with the original graph at both points.
-/

@[expose] public section

namespace JSPPenrose.NonlinearEvans

noncomputable section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace
open EllipticPdes.Sobolev EllipticPdes.Regularity

theorem interiorDifference_value_norm_le
    {domain region : Set (EuclideanSpace ℝ (Fin 3))}
    (hdomain : IsOpen domain) (hregion : MeasurableSet region) (hsubset : region ⊆ domain)
    (graph : H1amb domain) (hgraph : graph ∈ W12 domain)
    {cutoff : EuclideanSpace ℝ (Fin 3) → ℝ} (hcutoff : IsTestFn domain cutoff)
    {controlled : Set (EuclideanSpace ℝ (Fin 3))} (hcontrolled : region ⊆ controlled)
    (hone : ∀ᶠ point in 𝓝ˢ controlled, cutoff point = 1)
    (direction : Fin 3) (step : ℝ)
    (hshiftInside : ∀ point ∈ region, point + hshift direction step ∈ domain)
    (hshiftControlled : ∀ point ∈ region, point + hshift direction step ∈ controlled) :
    ‖interiorDifferenceGraph hdomain.measurableSet hregion direction step graph 0‖ ≤
      ‖cutoffMul hcutoff graph direction.succ‖ := by
  let localized : H01 domain :=
    ⟨cutoffMul hcutoff graph, cutoffMul_mem_H01_of_mem_W12 hdomain hcutoff hgraph⟩
  have hlocal : ∀ᵐ point ∂volume, point ∈ domain → point ∈ controlled →
      cutoffMul hcutoff graph 0 point = graph 0 point := by
    have h := (ae_restrict_iff' hdomain.measurableSet).mp
      (cutoff_graph_eq_on hcutoff graph hone)
    exact h.mono fun point hpoint hin hcontrol => hpoint hin hcontrol 0
  have hequal : interiorDifferenceComponent hdomain.measurableSet hregion direction step (graph 0) =
      interiorDifferenceComponent hdomain.measurableSet hregion direction step
        (cutoffMul hcutoff graph 0) := by
    apply Lp.ext
    filter_upwards [interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
        direction step hshiftInside (graph 0),
      interiorDifferenceComponent_ae hdomain.measurableSet hregion hsubset
        direction step hshiftInside (cutoffMul hcutoff graph 0),
      ae_restrict_of_ae hlocal,
      ae_restrict_of_ae (ae_comp_add_right (hshift direction step) hlocal), ae_restrict_mem hregion]
      with point horiginal hlocalized hpoint hshift hmem
    rw [horiginal, hlocalized, hpoint (hsubset hmem) (hcontrolled hmem),
      hshift (hshiftInside point hmem) (hshiftControlled point hmem)]
  change ‖interiorDifferenceComponent hdomain.measurableSet hregion direction step (graph 0)‖ ≤ _
  rw [hequal]
  change ‖restrictL2 (Ω := region)
    (diffQuot direction step (extendL2 hdomain.measurableSet ((localized : H1amb domain) 0)))‖ ≤ _
  calc
    _ ≤ ‖diffQuot direction step (extendL2 hdomain.measurableSet ((localized : H1amb domain) 0))‖ :=
      norm_restrictL2_le _
    _ ≤ ‖extendL2 hdomain.measurableSet ((localized : H1amb domain) direction.succ)‖ :=
      norm_diffQuot_le_of_hasWeakDeriv direction _ _
        (hasWeakDeriv_extendL2_of_mem_H01 hdomain.measurableSet direction localized.property) step
    _ = _ := norm_extendL2 _ _

end

end JSPPenrose.NonlinearEvans
