import JSPPenrose.TimeExpansionGerm
import JSPPenrose.SupportPointwise

/-! At a regular interior point the signed expansion depends only on the germ of the oriented sublevel set. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}


open Exterior

variable {g : M → ℝ} {c : SmoothCoordinateChart M} {y : SpatialPoint}

theorem signedLevel_order_chart (data : SmoothInitialData M) (s : ℝ) (hy : y ∈ c.chart.target)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f (c.chart.symm y))
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 g (c.chart.symm y))
    (hr : mvfderiv (I:=𝓡∂ 3) f (c.chart.symm y) ≠ 0)
    (hr' : mvfderiv (I:=𝓡∂ 3) g (c.chart.symm y) ≠ 0)
    (hi : ∀ᶠ q in 𝓝 (c.chart.symm y), f q ≤ f (c.chart.symm y) → g q ≤ g (c.chart.symm y)) :
    signedLevel data s g (c.chart.symm y) ≤ signedLevel data s f (c.chart.symm y) := by
  have h : SupportsBelow (g ∘ c.chart.symm) (f ∘ c.chart.symm) y :=
    (c.chart.continuousAt_symm hy).eventually hi
  rw [signedLevel,signedLevel,← chartExpansion_intrinsic data s hy hf,
    ← chartExpansion_intrinsic data s hy hg]
  exact h.expansion (c.scalar_contDiffAt_of_contMDiffAt_two _ hy hf)
    (c.scalar_contDiffAt_of_contMDiffAt_two _ hy hg)
    (level_covector hy (hf.mdifferentiableAt (by norm_num)) hr)
    (level_covector hy (hg.mdifferentiableAt (by norm_num)) hr')
    (c.metricInCoordinates_posDef data hy) (c.tensorInCoordinates data) s

theorem signedLevel_same_leaf (data : SmoothInitialData M) (s : ℝ) (hc : p ∈ c.chart.source)
    (hf : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 f p)
    (hg : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 g p)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) (hr' : mvfderiv (I:=𝓡∂ 3) g p ≠ 0)
    (hi : ∀ᶠ q in 𝓝 p, f q ≤ f p ↔ g q ≤ g p) :
    signedLevel data s f p = signedLevel data s g p := by
  have hy := c.chart.map_source hc
  have h := signedLevel_order_chart (f:=f) (g:=g) data s hy
  have h' := signedLevel_order_chart (f:=g) (g:=f) data s hy
  rw [c.chart.left_inv hc] at h h'
  exact le_antisymm (h' hg hf hr' hr (hi.mono fun _ he => he.mpr))
    (h hf hg hr hr' (hi.mono fun _ he => he.mp))

end JSPPenrose.FixedProfileJet.ExhaustionData
