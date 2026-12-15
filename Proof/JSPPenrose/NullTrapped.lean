import JSPPenrose.HorizonPenrose

/-! A weakly trapped boundary with a fixed componentwise choice of signs has strictly timelike charges, by conformal perturbation and the numerical rest estimate. -/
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

namespace NullEnd
open AsymptoticEnd

theorem trapped_bound (hc : d.IsComplete) (hd : e.HasRequiredDecay d)
    (hi : d.HasIntegrableConstraints) (hdec : d.SatisfiesDominantEnergyCondition)
    (hb : ((𝓡∂ 3).boundary X).Nonempty)
    (B : ConnectedComponents (BoundaryPoint X) → HorizonSign)
    (hs : ∀ p : BoundaryPoint X, d.boundaryUnitNormal.nullExpansion
      (B (ConnectedComponents.mk p)) p ≤ 0)
    (q : ADMCharges (e.metricInCoordinates d) (e.tensorInCoordinates d))
    (hr : HalfInequality.{u}) :
    penroseAreaRadius d.minimumSmoothEnclosingArea ≤ q.mass ∧ ‖q.momentum‖ < q.energy := by
  let : SigmaCompactSpace X := e.sigmaCompactSpace
  have hk := hb.mono e.boundary_subset
  obtain ⟨A,f,hf,hp,hn,ht,_,he,h₂,L,hL,_,hflux⟩ :=
    e.exists_second_order_scalar_with_negative_flux d hd hk
  have h₀ := fun x => (hp x).le
  let c := -L / (2 * Real.pi)
  have hpos : 0 < c := div_pos (neg_pos.mpr hL) (by positivity)
  have hh : ∀ t : ℝ, 0 < t → ‖q.momentum‖ < q.energy+t*c →
      penroseAreaRadius d.minimumSmoothEnclosingArea ≤
        invariantMass (q.energy+t*c) ‖q.momentum‖ := by
    intro t htp hq
    let D := d.conformalPerturbation f hf h₀ t htp.le
    obtain ⟨Q,hE,hP⟩ := e.exists_conformalPerturbation_admCharges_of_first_order_decay
      d f hf h₀ t htp.le hd 1 (by norm_num) (h₂.mono_order (by norm_num)) q L hflux
    have heq : Q.energy = q.energy+t*c := by rw [hE]; dsimp only [c]; ring
    have hw : StrictTimelike D e Q := by
      refine ⟨hb,d.isComplete_conformalPerturbation f hf h₀ t htp.le hc,
        e.hasRequiredDecay_conformalPerturbation d f hf h₀ t htp.le hd 1 (by norm_num) h₂,
        A.conformalPerturbation_hasIntegrableConstraints hd hk hi hdec f hf h₀ h₂ he t htp.le,
        A.strictDominantEnergy f hf h₀ he hdec t htp,⟨B,fun p => ?_⟩,by rwa [heq,hP]⟩
      exact d.conformalPerturbation_boundaryExpansion_neg f hf h₀ t htp _ p (hs p)
        (by rw [hn p]; norm_num)
    have ht' := (replaces_strict_ends e D Q hw).of_rest_bound hw.decay hk
      fun G E hG => ((AMOuter.generic_searches e).prepares G E hG).of_half_inequality hr
    obtain ⟨M,hM,hu⟩ := exists_positive_upperBound_of_tendsto_zero f hf.continuous ht
    have ha := (d.conformalPerturbation_minimumArea_bounds f hf h₀ M hM.le hu t htp.le).1
    rw [ADMCharges.mass,heq,hP] at ht'
    exact (penroseAreaRadius_mono ha).trans ht'
  have h := strict_timelike_limit hpos hh
  have ha := d.minimumSmoothEnclosingArea_pos e hd hb
  exact ⟨h.1,h.2 (Real.sqrt_pos.mpr (div_pos ha (by positivity)))⟩

end NullEnd

end JSPPenrose.FixedProfileJet.ExhaustionData
