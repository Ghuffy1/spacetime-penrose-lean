import JSPPenrose.BlendCompactWeights

/-! The trace of the recovered tensor equals minus half of the momentum trace in the interpolated metric. -/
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

theorem half_trace_identity (data : SmoothInitialData M) (point : M) :
    data.intrinsicTrace (fun p => data.secondFundamentalForm p -
      (data.intrinsicTrace data.secondFundamentalForm p / 2) • data.metric.inner p) point =
      -(data.intrinsicTrace data.secondFundamentalForm point / 2) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let trace := data.intrinsicTrace data.secondFundamentalForm point / 2
  have hdimension : Module.finrank ℝ (SpatialTangent point) = 3 := by
    change Module.finrank ℝ SpatialPoint = 3
    simp [SpatialPoint]
  have hmetric : (MetricContraction.metricInnerForm : SpatialTangent point →L[ℝ] SpatialTangent point →L[ℝ] ℝ) =
      data.metric.inner point := by ext a b; rfl
  have h := MetricContraction.trace_affine_inner (data.secondFundamentalForm point) 1 (-trace)
  rw [hdimension] at h
  change MetricContraction.trace
    (data.secondFundamentalForm point - trace • data.metric.inner point) = - trace
  calc
    _ = 1 * MetricContraction.trace (data.secondFundamentalForm point) + (-trace) * (3 : ℝ) := by
      rw [hmetric, one_smul] at h
      norm_num at h
      have he : data.secondFundamentalForm point - trace • data.metric.inner point =
          data.secondFundamentalForm point + -trace • data.metric.inner point := by
        ext a b
        simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [he, one_mul, neg_mul]
      exact h
    _ = _ := by change 1 * data.intrinsicTrace data.secondFundamentalForm point + (-trace) * 3 = -trace; dsimp only [trace]; ring

def weightedGram (x : M × ℝ × ℝ) : CovariantTensor :=
  (1 - x.2.1) • F.frameGram e x.1 + x.2.1 • G.frameGram e x.1

def momentEntry (i j : SpatialIndex) (p : M) :=
  F.traceReversedData.secondFundamentalForm p (e i p) (e j p)

def weightedTrace (x : M × ℝ × ℝ) : ℝ :=
  ∑ i, ∑ j, (weightedGram F G e x)⁻¹ i j *
    (momentEntry F e i j x.1 +
      x.2.2 * (momentEntry G e i j x.1 - momentEntry F e i j x.1))

theorem smoothed_frame_trace {U : Set M} (he : IsLocalFrameOn (𝓡∂ 3) SpatialPoint ∞ e U)
    (ht : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ time) (c d l u scale : ℝ) (p : M) (hp : p ∈ U) :
    let result := F.fullExactSmoothedData G time ht c d l u scale
    result.intrinsicTrace result.secondFundamentalForm p =
      -(weightedTrace F G e (p,fullExactBlendWeight c d scale (time p),
        gaussianMomentumCutoff l u (scale*time p)) / 2) := by
  let D := F.fullExactMomentumData G time ht c d l u scale
  let x := (p,fullExactBlendWeight c d scale (time p),gaussianMomentumCutoff l u (scale*time p))
  have hgram : D.frameGram e p = weightedGram F G e x := by
    ext i j
    change fullExactMetricForm F G time c d scale p (e i p) (e j p) = _
    simp only [fullExactMetricForm, add_apply, smul_apply, smul_eq_mul, weightedGram, x,
      Matrix.add_apply, Matrix.smul_apply]
    rfl
  have hh := half_trace_identity D p
  rw [D.intrinsicTrace_eq_frameSum D.secondFundamentalForm he hp,hgram] at hh
  have hentry (i j : SpatialIndex) :
      D.secondFundamentalForm p (e i p) (e j p) =
        momentEntry F e i j x.1 + x.2.2 * (momentEntry G e i j x.1 - momentEntry F e i j x.1) := by
    change fullMomentumBlend F G time l u scale p (e i p) (e j p) = _
    simp only [fullMomentumBlend,add_apply,smul_apply,smul_eq_mul,sub_apply,momentEntry,x]
  simp_rw [hentry] at hh
  exact hh

end JSPPenrose.FixedProfileJet.ExhaustionData
