import JSPPenrose.BlendFrameTrace
import JSPPenrose.BlendMetricBound

/-! At time zero the metrics agree. The inverse Gram matrix is common, so the momentum trace is a convex combination of the two incoming traces. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open SmoothInitialData CollarConstraint FiberBundle
open scoped Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M]

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (F G : SmoothInitialData M) {K : Set M} {time : M → ℝ}

variable (e : SpatialIndex → SpatialVectorField M)

variable {U : Set M} (he : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ e U)
  (hU : IsOpen U) {x : M × ℝ × ℝ}

def traceValue (p : M) : ℝ := F.intrinsicTrace F.secondFundamentalForm p

theorem gram_eq_at {p : M} (heq : G.metric.inner p = F.metric.inner p) :
    G.frameGram e p = F.frameGram e p := by
  ext i j
  change G.metric.inner p (e i p) (e j p) = F.metric.inner p (e i p) (e j p)
  rw [heq]

include he

theorem moment_sum {p : M} (hp : p ∈ U) :
    ∑ i, ∑ j, (F.frameGram e p)⁻¹ i j * momentEntry F e i j p = -2 * traceValue F p := by
  unfold momentEntry traceValue
  rw [← F.intrinsicTrace_eq_frameSum _ he hp, F.traceReversedData_intrinsicTrace]

theorem weightedTrace_bound {T : ℝ}
    (hp : x.1 ∈ U) (hx : x ∈ blendBox K)
    (ht : ∀ p ∈ K, 0 ≤ time p) (hz : blendSize time x ≤ 0)
    (heq : time x.1 = 0 → G.metric.inner x.1 = F.metric.inner x.1)
    (hf : |traceValue F x.1| < T)
    (hg : time x.1 = 0 → |traceValue G x.1| < T) :
    (weightedGram F G e x).det ≠ 0 ∧ |weightedTrace F G e x| < 2*T := by
  have hz' := blend_zero hx ht hz
  have ha : weightedGram F G e x = F.frameGram e x.1 := by
    unfold weightedGram
    rcases hz' with h|h
    · rw [gram_eq_at F G e (heq h),← add_smul,sub_add_cancel,one_smul]
    simp only [h.1,sub_zero,one_smul,zero_smul,add_zero]
  refine ⟨by rw [ha]; exact F.frameGram_det_ne_zero he hp,?_⟩
  unfold weightedTrace
  rw [ha]
  rcases hz' with h|h
  · have he' := gram_eq_at F G e (heq h)
    have hlin (i j : SpatialIndex) :
        (F.frameGram e x.1)⁻¹ i j *
          (momentEntry F e i j x.1 + x.2.2 * (momentEntry G e i j x.1 - momentEntry F e i j x.1)) =
        (1-x.2.2) * ((F.frameGram e x.1)⁻¹ i j * momentEntry F e i j x.1) +
          x.2.2 * ((G.frameGram e x.1)⁻¹ i j * momentEntry G e i j x.1) := by
      rw [he']
      ring
    simp_rw [hlin, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [moment_sum F e he hp,moment_sum G e he hp]
    have hv := hx.2.2
    have hmax := max_lt hf (hg h)
    apply (abs_add_le _ _).trans_lt
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hv.2),
      abs_of_nonneg hv.1,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hmax,mul_le_mul_of_nonneg_left (le_max_left |traceValue F x.1|
      |traceValue G x.1|) (sub_nonneg.mpr hv.2),
      mul_le_mul_of_nonneg_left (le_max_right |traceValue F x.1| |traceValue G x.1|) hv.1]
  simp only [h.2,zero_mul,add_zero]
  rw [moment_sum F e he hp,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_lt_mul_of_pos_left hf (by norm_num)

end JSPPenrose.FixedProfileJet.ExhaustionData
