import JSPPenrose.EndAmplification
import JSPPenrose.EndTransfer

/-! The original compact set to be protected can be chosen before the new data or a cut is known. A uniform lower metric bound suffices in the far region. -/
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

variable [T2Space M] [ConnectedSpace M]

theorem protected_compact (hd : e.HasRequiredDecay data) (he : e.compactSet.Nonempty)
    {b c : ℝ} (hb : 0 < b) (hc : 1 < c) :
    ∃ K : Set M, IsCompact K ∧ ∀ D : SmoothInitialData M,
      (∀ p (v : SpatialTangent p), b * data.metric.inner p v v ≤ D.metric.inner p v v) →
      (∀ p ∈ K, ∀ v : SpatialTangent p, data.metric.inner p v v ≤ c * D.metric.inner p v v) →
      data.minimumSmoothEnclosingArea ≤ c^2 * D.minimumSmoothEnclosingArea := by
  obtain ⟨γ,hγ,hγ',ha⟩ := end_amplification hd he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hb hγ'
  obtain ⟨H,K,hK,hH,hg,hf⟩ := ha n c hc
  refine ⟨K,hK,?_⟩
  intro D hl hu
  have hc0 : 0 < c := zero_lt_one.trans hc
  apply end_transfer_area H hH hc0
  intro p v
  by_cases hp : p ∈ K
  · rw [sq,mul_assoc]
    exact (hg p v).trans (mul_le_mul_of_nonneg_left (hu p hp v) hc0.le)
  exact (hf p hp v).trans ((mul_le_mul_of_nonneg_right hn.le (data.metric_nonneg p v)).trans
    ((hl p v).trans (le_mul_of_one_le_left (D.metric_nonneg p v) (one_le_pow₀ hc.le))))

theorem protected_radius (hd : e.HasRequiredDecay data) (he : e.compactSet.Nonempty)
    {b c : ℝ} (hb : 0 < b) (hc : 1 < c) :
    ∃ K : Set M, IsCompact K ∧ ∀ D : SmoothInitialData M,
      (∀ p (v : SpatialTangent p), b * data.metric.inner p v v ≤ D.metric.inner p v v) →
      (∀ p ∈ K, ∀ v : SpatialTangent p, data.metric.inner p v v ≤ c * D.metric.inner p v v) →
      penroseAreaRadius data.minimumSmoothEnclosingArea ≤
        c * penroseAreaRadius D.minimumSmoothEnclosingArea := by
  obtain ⟨K,hK,h⟩ := protected_compact hd he hb hc
  exact ⟨K,hK,fun D hl hu => (penroseAreaRadius_mono (h D hl hu)).trans_eq
    (radius_mul_sq (zero_le_one.trans hc.le) _)⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
