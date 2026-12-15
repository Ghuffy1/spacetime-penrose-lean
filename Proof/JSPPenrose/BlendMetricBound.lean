import JSPPenrose.BlendCompactWeights
import JSPPenrose.ProfileTensorNormBounds

/-! Uniform quadratic form control of the exact interpolation on the exterior side, down to the seam. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 130000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open SmoothInitialData CollarConstraint FiberBundle
open scoped Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (F G : SmoothInitialData M) {K : Set M} {time : M → ℝ}


def metricDifference (p : M) : ℝ :=
  Real.sqrt (F.intrinsicTensorNormSq (fun q => G.metric.inner q - F.metric.inner q) p)

theorem metricDifference_continuous : Continuous (metricDifference F G) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨F.metric.toRiemannianMetric⟩
  apply Continuous.sqrt
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (F.intrinsicTensorNormSq_smoothAt
    (G.metric.contMDiff.sub_section F.metric.contMDiff x)).continuousAt

theorem metricDifference_zero (p : M) (h : G.metric.inner p = F.metric.inner p) :
    metricDifference F G p = 0 := by
  unfold metricDifference
  rw [(F.intrinsicTensorNormSq_eq_zero_iff _ _).mpr (by rw [h]; ext u v; simp),Real.sqrt_zero]

theorem metricDifference_bounds (p : M) (v : SpatialTangent p) :
    |G.metric.inner p v v - F.metric.inner p v v| ≤
      metricDifference F G p * F.metric.inner p v v := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨F.metric.toRiemannianMetric⟩
  have h := MetricContraction.apply_abs_le_sqrt_normSq (G.metric.inner p - F.metric.inner p) v v
  rw [mul_assoc, ← pow_two, ← F.tangentNorm_eq_bundle_norm, F.tangentNorm_sq] at h
  exact h

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem blend_zero {x : M × ℝ × ℝ} (hx : x ∈ blendBox K)
    (ht : ∀ p ∈ K, 0 ≤ time p) (hz : blendSize time x ≤ 0) :
    time x.1 = 0 ∨ x.2.1 = 0 ∧ x.2.2 = 0 := by
  rcases (ht _ hx.1).eq_or_lt with h|h
  · exact Or.inl h.symm
  have ha : x.2.1 + x.2.2 ≤ 0 := nonpos_of_mul_nonpos_left hz h
  exact Or.inr ⟨by linarith only [ha,hx.2.1.1,hx.2.2.1],
    by linarith only [ha,hx.2.1.1,hx.2.2.1]⟩

theorem metric_control (hK : IsCompact K)
    (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (hp : ∀ p ∈ K, 0 ≤ time p)
    (he : ∀ p ∈ K, time p = 0 → G.metric.inner p = F.metric.inner p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L > (0:ℝ), ∀ c d l u scale : ℝ, l < u → u < 1 → L ≤ scale → ∀ p ∈ K,
      ∀ v : SpatialTangent p,
        |(F.fullExactSmoothedData G time ht c d l u scale).metric.inner p v v -
          F.metric.inner p v v| ≤ ε * F.metric.inner p v v := by
  let P := fun x : M × ℝ × ℝ => |x.2.1| * metricDifference F G x.1 < ε
  have hP : ∀ x ∈ blendBox K, blendSize time x ≤ 0 → ∀ᶠ y in 𝓝 x, P y := by
    intro x hx hz
    have hc : Continuous (fun z : M × ℝ × ℝ => |z.2.1| * metricDifference F G z.1) :=
      continuous_snd.fst.abs.mul ((metricDifference_continuous F G).comp continuous_fst)
    apply hc.continuousAt.eventually_lt continuousAt_const
    rcases blend_zero hx hp hz with h|h
    · rw [metricDifference_zero _ _ _ (he x.1 hx.1 h),mul_zero]
      exact hε
    rw [h.1,abs_zero,zero_mul]
    exact hε
  obtain ⟨L,hL,h⟩ := blend_control hK time ht.continuous hp P hP
  refine ⟨L,hL,fun c d l u scale ho hu hs p hpk v => ?_⟩
  have hc := h c d l u scale ho hu hs p hpk
  let w := fullExactBlendWeight c d scale (time p)
  change |w| * metricDifference F G p < ε at hc
  change |fullExactMetricForm F G time c d scale p v v - F.metric.inner p v v| ≤ _
  have heq : fullExactMetricForm F G time c d scale p v v - F.metric.inner p v v =
      w * (G.metric.inner p v v - F.metric.inner p v v) := by
    simp only [fullExactMetricForm,w,add_apply,
      smul_apply,smul_eq_mul]
    ring
  rw [heq,abs_mul]
  apply (mul_le_mul_of_nonneg_left (metricDifference_bounds F G p v) (abs_nonneg w)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc.le (by rw [← F.tangentNorm_sq]; positivity)

end JSPPenrose.FixedProfileJet.ExhaustionData
