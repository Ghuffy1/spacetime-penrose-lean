import JSPPenrose.FlowChartMetric

/-! Conjugation by a spatial chart and transfer of metric scaling to the manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.SmoothFlow

universe u
variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]


open SmoothInitialData FiberBundle
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable (c : SmoothCoordinateChart M) (g : SmoothInitialData M)
  {V : SpatialVectorField M} {y : SpatialPoint} {p : M}

def push (p : M) (v : SpatialTangent p) : SpatialPoint :=
  mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) c.chart p v

lemma push_metric (hp : p ∈ c.chart.source) (v w : SpatialTangent p) :
    form c g (c.chart p) (push c p v) (push c p w) = g.metric.inner p v w := by
  obtain ⟨y,hy,rfl⟩ : ∃ y ∈ c.chart.target, c.chart.symm y = p :=
    ⟨c.chart p,c.chart.map_source hp,c.chart.left_inv hp⟩
  rw [c.chart.right_inv hy, form_at]
  have h (u : SpatialTangent (c.chart.symm y)) :
      c.inverseDifferential y (push c (c.chart.symm y) u) = u := by
    have he := c.chart_differentiable.symm_comp_deriv hp
    rw [c.chart.right_inv hy] at he
    exact DFunLike.congr_fun he u
  rw [h,h]

def step (F : SpatialPoint → SpatialPoint) : M → M := c.chart.symm ∘ (F ∘ c.chart)

lemma step_smooth {F : SpatialPoint → SpatialPoint} (hp : p ∈ c.chart.source)
    (ht : F (c.chart p) ∈ c.chart.target) (hf : ContDiffAt ℝ ∞ F (c.chart p)) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (step c F) p :=
  (c.inverse_smooth.contMDiffAt (c.chart.open_target.mem_nhds ht)).comp p
    (hf.contMDiffAt.comp p (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hp)))

lemma step_diff {F : SpatialPoint → SpatialPoint} (hp : p ∈ c.chart.source)
    (ht : F (c.chart p) ∈ c.chart.target) (hf : ContDiffAt ℝ ∞ F (c.chart p))
    (v : SpatialTangent p) :
    mfderiv (𝓡∂ 3) (𝓡∂ 3) (step c F) p v =
      c.inverseDifferential (F (c.chart p)) (fderiv ℝ F (c.chart p) (push c p v)) := by
  have hc := c.chart_differentiable.mdifferentiableAt hp
  have hd : MDifferentiableAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint) F (c.chart p) :=
    (hf.differentiableAt (by simp)).mdifferentiableAt
  have hu := c.chart_differentiable.mdifferentiableAt_symm ht
  unfold step
  rw [mfderiv_comp p hu (hd.comp p hc),mfderiv_comp p hd hc,mfderiv_eq_fderiv]
  rfl

lemma step_metric {F : SpatialPoint → SpatialPoint} (hp : p ∈ c.chart.source)
    (ht : F (c.chart p) ∈ c.chart.target) (hf : ContDiffAt ℝ ∞ F (c.chart p))
    (v w : SpatialTangent p) :
    g.metric.inner (step c F p) (mfderiv (𝓡∂ 3) (𝓡∂ 3) (step c F) p v)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (step c F) p w) =
      form c g (F (c.chart p)) (fderiv ℝ F (c.chart p) (push c p v))
        (fderiv ℝ F (c.chart p) (push c p w)) := by
  rw [step_diff c hp ht hf, step_diff c hp ht hf,form_at]
  rfl

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
