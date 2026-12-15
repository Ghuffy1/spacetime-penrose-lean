import JSPPenrose.AMOuterTests

/-! Positive sums of consistently oriented local defining functions remain regular. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

variable {A V K : Set SpatialPoint} {w : SpatialPoint → ℝ}
    {x y a u : SpatialPoint} {t d R r s k l : ℝ}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {c : SmoothCoordinateChart M} {D E Z : Set M} {p : M}


variable {f g : M → ℝ}

/-- A derivative pointing strictly into the local sublevel cannot pair
positively with the derivative of any other function of the same sign. -/
theorem regular_add (hi : (𝓡∂ 3).IsInteriorPoint p)
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ f) (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ g)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0)
    (hs : ∀ᶠ z in 𝓝 p, f z ≤ f p → g z ≤ g p) :
    mvfderiv (I:=𝓡∂ 3) (fun z => f z + g z) p ≠ 0 := by
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  let y := c.chart p
  have hy : y ∈ c.chart.target := c.chart.map_source hc
  have he : c.chart.symm y = p := c.chart.left_inv hc
  let F := f ∘ c.chart.symm
  let G := g ∘ c.chart.symm
  have hF : DifferentiableAt ℝ F y := (c.scalar_contDiffAt f hf hy).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G y := (c.scalar_contDiffAt g hg hy).differentiableAt (by simp)
  have h' : SupportsBelow G F y :=
    (c.chart.continuousAt_symm hy).eventually (show ∀ᶠ z in 𝓝 (c.chart.symm y),
      f z ≤ f (c.chart.symm y) → g z ≤ g (c.chart.symm y) by rwa [he])
  have hv : grad F y ≠ 0 := level_covector hy (hf.mdifferentiableAt (by simp)) (by rwa [he])
  obtain ⟨v,hv⟩ := regular_direction hv
  have hn := h'.direction hF hG (v:=-v) (by rw [map_neg,hv]; norm_num)
  intro hzero
  have hsum := mvfderiv_comp y ((hf.add hg).mdifferentiableAt (by simp))
    (c.chart_differentiable.mdifferentiableAt_symm hy)
  rw [mvfderiv_eq_fderiv] at hsum
  have hz : fderiv ℝ (fun z => F z + G z) y v = 0 := by
    have hh := congrArg (fun L => L v) hsum
    change _ = mvfderiv (I:=𝓡∂ 3) (fun z => f z + g z) (c.chart.symm y)
      (mfderiv 𝓘(ℝ,SpatialPoint) (𝓡∂ 3) c.chart.symm y v) at hh
    rw [he,hzero,zero_apply] at hh
    exact hh
  rw [fderiv_fun_add hF hG,add_apply,hv] at hz
  rw [map_neg] at hn
  linarith

end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
