import JSPPenrose.BlendTraceContinuous
import JSPPenrose.BlendZeroTrace

/-! Any strict shared bound on the exterior trace and the joined trace at the seam holds throughout the smoothed exterior for sufficiently large scales. -/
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


theorem trace_control (hK : IsCompact K)
    (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (hp : ∀ p ∈ K, 0 ≤ time p)
    (he : ∀ p ∈ K, time p = 0 → G.metric.inner p = F.metric.inner p)
    {T : ℝ} (hf : ∀ p ∈ K, |traceValue F p| < T)
    (hg : ∀ p ∈ K, time p = 0 → |traceValue G p| < T) :
    ∃ L > (0:ℝ), ∀ c d l u scale : ℝ, l < u → u < 1 → L ≤ scale → ∀ p ∈ K,
      |traceValue (F.fullExactSmoothedData G time ht c d l u scale) p| < T := by
  let P := fun x : M × ℝ × ℝ => ∃ e : SpatialIndex → SpatialVectorField M, ∃ U : Set M,
    IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ e U ∧ x.1 ∈ U ∧ |weightedTrace F G e x| < 2*T
  have hP : ∀ x ∈ blendBox K, blendSize time x ≤ 0 → ∀ᶠ y in 𝓝 x, P y := by
    intro x hx hz
    let τ := trivializationAt SpatialPoint (SpatialTangent : M → Type _) x.1
    let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
    have hframe := τ.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
    have hmem : x.1 ∈ τ.baseSet := mem_baseSet_trivializationAt SpatialPoint _ _
    obtain ⟨hd,hb⟩ := weightedTrace_bound F G _ hframe hmem hx hp hz (he _ hx.1)
      (hf _ hx.1) (hg _ hx.1)
    have hc := weightedTrace_continuousAt F G _ hframe τ.open_baseSet hmem hd
    have hnear : ∀ᶠ z : M × ℝ × ℝ in 𝓝 x, z.1 ∈ τ.baseSet :=
      continuousAt_fst.eventually (τ.open_baseSet.eventually_mem hmem)
    filter_upwards [hnear,hc.abs.eventually_lt continuousAt_const hb] with z hzn hzt
    exact ⟨_,_,hframe,hzn,hzt⟩
  obtain ⟨L,hL,h⟩ := blend_control hK time ht.continuous hp P hP
  refine ⟨L,hL,fun c d l u scale ho hu hs p hpk => ?_⟩
  obtain ⟨e,U,hframe,hmem,hb⟩ := h c d l u scale ho hu hs p hpk
  unfold traceValue
  rw [smoothed_frame_trace F G e hframe ht c d l u scale p hmem,abs_neg,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),mul_comm T]
  exact hb

end JSPPenrose.FixedProfileJet.ExhaustionData
