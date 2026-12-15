import JSPPenrose.TimelikeLimit

/-! Use the actual decaying scalar and its charges to turn any failure on marginal data into a failure on strictly trapped data with strict dominant energy and timelike charges. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data D : SmoothInitialData M}
    {e : AsymptoticEnd M}
local notation "𝓓" => M ≃ₘ⟮𝓡∂ 3,𝓡∂ 3⟯ M

variable [T2Space M]

structure MarginalData (data : SmoothInitialData M) (e : AsymptoticEnd M) : Prop where
  complete : data.IsComplete
  decay : e.HasRequiredDecay data
  integrable : data.HasIntegrableConstraints
  dominant : data.SatisfiesDominantEnergyCondition
  marginal : data.HasMarginalBoundary

variable [ConnectedSpace M]

theorem MarginalData.of_timelike_bounds (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (ht : ∀ (D : SmoothInitialData M)
      (Q : ADMCharges (e.metricInCoordinates D) (e.tensorInCoordinates D)),
      StrictTimelike D e Q → penroseAreaRadius D.minimumSmoothEnclosingArea ≤ Q.mass) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) := by
  rcases eq_empty_or_nonempty ((𝓡∂ 3).boundary M) with he|he
  · rw [empty_boundary_radius data he]
    exact ⟨Real.sqrt_nonneg _,fun hp => (lt_irrefl _ hp).elim⟩
  obtain ⟨_,f,hf,hn,_,_,_,_,_,_,_,_,_,_,s,hs,_,sign,_,_,_,_,h1,h2,h3,_,q₀,Q,h4,_,_⟩ :=
    e.exists_actual_conformal_family data h.decay (he.mono e.boundary_subset) h.integrable
      h.dominant h.marginal h.complete
  apply strict_timelike_limit hs
  intro t hp hq
  let t' : ℝ≥0 := ⟨t,hp.le⟩
  let D := data.conformalPerturbation f hf hn t' t'.property
  obtain ⟨hcomp,hdec,hi⟩ := h1 t'
  obtain ⟨hd,hb⟩ := h2 t' hp
  obtain ⟨hE,hP⟩ := h4 t'
  rw [q₀.energy_unique q] at hE
  rw [q₀.momentum_unique q] at hP
  have hq' : ‖(Q t').momentum‖ < (Q t').energy := by rw [hE,hP]; exact hq
  have hr := ht D (Q t') ⟨he,hcomp,hdec,hi,hd,⟨sign,hb⟩,hq'⟩
  rw [ADMCharges.mass,hE,hP] at hr
  exact (penroseAreaRadius_mono (h3 t').1).trans hr

theorem MarginalData.strict_counterexample (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hfail : q.mass < penroseAreaRadius data.minimumSmoothEnclosingArea) :
    ∃ (D : SmoothInitialData M) (Q : ADMCharges (e.metricInCoordinates D) (e.tensorInCoordinates D)),
      StrictTimelike D e Q ∧ Q.mass < penroseAreaRadius D.minimumSmoothEnclosingArea := by
  by_contra! h'
  exact hfail.not_ge (h.of_timelike_bounds q h').1

end JSPPenrose.FixedProfileJet.ExhaustionData
