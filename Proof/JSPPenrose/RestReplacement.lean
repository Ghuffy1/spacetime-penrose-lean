import JSPPenrose.RestExterior

/-! Quantitative rest-end replacement sufficient for the numerical bound. No convergence of minimizers or enclosing areas is assumed. -/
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

variable [T2Space M] {m : ℝ}

def RestReplacement (data : SmoothInitialData M) (e : AsymptoticEnd M) (m : ℝ) : Prop :=
  ∃ b > (0:ℝ), ∀ c > (1:ℝ), ∀ K : Set M, IsCompact K → ∀ η > (0:ℝ),
    ∃ D : SmoothInitialData M, ∃ E ≤ m+η, RestExterior D e E ∧
      (∀ p (v : SpatialTangent p), b * data.metric.inner p v v ≤ D.metric.inner p v v) ∧
      (∀ p ∈ K, ∀ v : SpatialTangent p, data.metric.inner p v v ≤ c * D.metric.inner p v v)

variable [ConnectedSpace M]

theorem RestReplacement.for_radius (h : RestReplacement data e m)
    (hd : e.HasRequiredDecay data) (he : e.compactSet.Nonempty)
    {c η : ℝ} (hc : 1 < c) (hη : 0 < η) :
    ∃ D : SmoothInitialData M, ∃ E ≤ m+η, RestExterior D e E ∧
      penroseAreaRadius data.minimumSmoothEnclosingArea ≤
        c * penroseAreaRadius D.minimumSmoothEnclosingArea := by
  obtain ⟨b,hb,hr⟩ := h
  obtain ⟨K,hK,hk⟩ := protected_radius hd he hb hc
  obtain ⟨D,E,hE,hD,hl,hu⟩ := hr c hc K hK η hη
  exact ⟨D,E,hE,hD,hk D hl hu⟩

theorem RestReplacement.of_rest_bound (h : RestReplacement data e m)
    (hd : e.HasRequiredDecay data) (he : e.compactSet.Nonempty)
    (hr : ∀ (D : SmoothInitialData M) E, RestExterior D e E →
      penroseAreaRadius D.minimumSmoothEnclosingArea ≤ E) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ m := by
  have hc : Continuous (fun t : ℝ => (1+t)*(m+t)) := by fun_prop
  have ht : Tendsto (fun t : ℝ => (1+t)*(m+t)) (𝓝[>] 0) (𝓝 m) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t h'
  have hp : 0 < t := h'
  obtain ⟨D,E,hE,hD,ha⟩ := h.for_radius hd he (lt_add_of_pos_right 1 hp) hp
  exact ha.trans (mul_le_mul_of_nonneg_left ((hr D E hD).trans hE) (by positivity))

theorem MarginalData.of_rest_bounds (h : MarginalData data e)
    (q : ADMCharges (e.metricInCoordinates data) (e.tensorInCoordinates data))
    (hp : ∀ (D : SmoothInitialData M)
      (Q : ADMCharges (e.metricInCoordinates D) (e.tensorInCoordinates D)),
      StrictTimelike D e Q → RestReplacement D e Q.mass)
    (hr : ∀ (D : SmoothInitialData M) E, RestExterior D e E →
      penroseAreaRadius D.minimumSmoothEnclosingArea ≤ E) :
    penroseAreaRadius data.minimumSmoothEnclosingArea ≤ q.mass ∧
      (0 < penroseAreaRadius data.minimumSmoothEnclosingArea → ‖q.momentum‖ < q.energy) :=
  h.of_timelike_bounds q fun D Q ht =>
    (hp D Q ht).of_rest_bound ht.decay (ht.boundary.mono e.boundary_subset) hr

end JSPPenrose.FixedProfileJet.ExhaustionData
