import JSPPenrose.HorizonOriginal
import JSPPenrose.AMOuterNumerical
import JSPPenrose.MinimumEnclosingAreaPositive

/-! The mixed-sign statement with nonempty boundary on the original connected manifold, reduced to the reflected Riemannian inequality. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

universe u
open SmoothInitialData RestCorrection Robinson
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    {d : SmoothInitialData X} {e : AsymptoticEnd X}
    {q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)}

theorem MarginalData.timelike_from_half (h : MarginalData d e)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hr : HalfInequality.{u}) : ‖q.momentum‖ < q.energy := by
  apply (h.numerical_from_half q hr).2
  have hp := d.minimumSmoothEnclosingArea_pos e h.decay hb
  exact Real.sqrt_pos.mpr (div_pos hp (by positivity))

theorem MarginalData.rigidity_from_half (h : MarginalData d e)
    (hb : ((𝓡∂ 3).boundary X).Nonempty) (ho : d.HasOutermostBoundary)
    (he : q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea)
    (hr : HalfInequality.{u}) : ∃ Φ, Patch.Realizes d q.mass Φ := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  let : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 3)
  obtain ⟨σ,hσ⟩ := d.hasMarginalBoundary_iff_exists_signs.mp h.marginal
  have hout := (d.hasOutermostBoundary_iff_end e h.decay (hb.mono e.boundary_subset)).mp ho
  have hp := d.minimumSmoothEnclosingArea_pos e h.decay hb
  have hA : d.minimumSmoothEnclosingArea = 16 * Real.pi * q.mass ^ 2 := by
    rw [he,penroseAreaRadius,Real.sq_sqrt (by positivity)]
    exact (mul_div_cancel₀ _ (by positivity : 16 * Real.pi ≠ 0)).symm
  exact Cuts.original_rigidity (CompactExhaustion.choice X)
    (h.timelike_from_half hb q hr) h.decay h.complete h.integrable h.dominant hb
    (σ:=σ) hσ hout hA hr

theorem spacetime_penrose_nonempty_of_half (d : SmoothInitialData X) (e : AsymptoticEnd X)
    (hc : d.IsComplete) (hd : e.HasRequiredDecay d) (hi : d.HasIntegrableConstraints)
    (hdec : d.SatisfiesDominantEnergyCondition) (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (hm : d.HasMarginalBoundary) (ho : d.HasOutermostBoundary) (hr : HalfInequality.{u}) :
    Nonempty (ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d)) ∧
    ∀ q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d),
      ‖q.momentum‖ < q.energy ∧ penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧
      (q.mass = penroseAreaRadius d.minimumSmoothEnclosingArea →
        ∃ Φ, Patch.Realizes d q.mass Φ) := by
  have h : MarginalData d e := ⟨hc,hd,hi,hdec,hm⟩
  exact ⟨e.nonempty_admCharges d hd hi,fun q =>
    ⟨h.timelike_from_half hb q hr,(h.numerical_from_half q hr).1,
      fun he => h.rigidity_from_half (q:=q) hb ho he hr⟩⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
