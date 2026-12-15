import JSPPenrose.AMOuterMinPlane

/-! A fourth-order perturbation makes an interior touching test strict without changing curvature. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
namespace AMOuter
open SupportGap

namespace Minimum
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [T2Space M]
    {D : SmoothInitialData M} {c : SmoothCoordinateChart M} {E T S K : Set M} {p : M}
    {u v f g F a b η ψ : M → ℝ} {α β ν m δ ε L C B : ℝ}
attribute [local instance] minMeasurable minBorel
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞
open JSPPenrose.AMOuter SmoothInitialData

open Curvature
variable [SigmaCompactSpace M] {x : SpatialPoint}

theorem strictify_chart (D : SmoothInitialData M)
    (hx : x ∈ c.chart.target) (hf : C∞ f)
    (hr : mvfderiv (I:=𝓡∂ 3) f (c.chart.symm x) ≠ 0) :
    ∃ g : M → ℝ, C∞ g ∧ g (c.chart.symm x) = f (c.chart.symm x) ∧
      mvfderiv (I:=𝓡∂ 3) g (c.chart.symm x) ≠ 0 ∧
      D.levelMeanCurvature g (c.chart.symm x) = D.levelMeanCurvature f (c.chart.symm x) ∧
      ∀ᶠ y in 𝓝 (c.chart.symm x), f y ≤ 0 → y ≠ c.chart.symm x → g y < 0 := by
  let φ := f ∘ c.chart.symm
  let w := strictTest φ x
  have hv := level_covector hx (hf.mdifferentiable (by simp) _) hr
  have hφ : ContDiffAt ℝ 2 φ x := (c.scalar_contDiffAt _ hf hx).of_le (by simp)
  obtain ⟨he,hh⟩ := strictTest_jets (c.metricInCoordinates D) hφ
  have ht := c.chart.map_target hx
  have hw : Germ w x := by
    have hq : ContDiff ℝ ∞ (fun y : SpatialPoint => ‖y-x‖^2) :=
      (show ContDiff ℝ ∞ (fun y : SpatialPoint => y-x) from contDiff_id.sub contDiff_const).norm_sq
        (𝕜:=ℝ)
    filter_upwards [c.chart.open_target.mem_nhds hx] with y hy
    exact (c.scalar_contDiffAt _ hf hy).sub (hq.mul hq).contDiffAt
  have hc : Tendsto c.chart (𝓝 (c.chart.symm x)) (𝓝 x) := by
    simpa only [c.chart.right_inv hx] using (c.chart.continuousAt ht).tendsto
  have hg : ∀ᶠ z in 𝓝 (c.chart.symm x),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ,ℝ) ∞ (w ∘ c.chart) z := by
    filter_upwards [c.chart.open_source.mem_nhds ht,hc.eventually hw] with y hy h
    exact h.contMDiffAt.comp y (c.chart_smooth.contMDiffAt (c.chart.open_source.mem_nhds hy))
  obtain ⟨g,hg,hge⟩ := germ_extend hg
  have hgc : g ∘ c.chart.symm =ᶠ[𝓝 x] w := by
    filter_upwards [(c.chart.continuousAt_symm hx).eventually hge,c.chart.open_target.mem_nhds hx]
      with y hy hy'
    simp only [Function.comp_apply,hy,c.chart.right_inv hy']
  have h₀ : g (c.chart.symm x) = f (c.chart.symm x) :=
    hgc.self_of_nhds.trans (strictTest_at _ _)
  have hn : Exterior.grad w x ≠ 0 := he.trans_ne hv
  obtain ⟨_,hreg,_⟩ := intrinsic_chart_leaf D 0 hx (strictTest_reg hφ) hn
  refine ⟨g,hg,h₀,(show mvfderiv (I:=𝓡∂ 3) g (c.chart.symm x) =
    mvfderiv (I:=𝓡∂ 3) (w ∘ c.chart) (c.chart.symm x) from hge.mfderiv_eq).trans_ne hreg,?_,?_⟩
  · have h' : chartExpansion D c 0 (g ∘ c.chart.symm) x = chartExpansion D c 0 w x :=
      test_germ EventuallyEq.rfl rfl hgc 0
    have h'' : chartExpansion D c 0 w x = chartExpansion D c 0 φ x := by
      unfold chartExpansion levelTest w
      rw [he,hh]
    have h₁ := h'.trans h''
    unfold φ at h₁
    rw [chartExpansion_intrinsic D 0 hx ((hg _).of_le (by simp)),
      chartExpansion_intrinsic D 0 hx ((hf _).of_le (by simp))] at h₁
    simpa only [zero_mul,add_zero] using h₁
  filter_upwards [hge,c.chart.open_source.mem_nhds ht] with y hy hy' hf' hne
  rw [hy]
  exact strictTest_neg (show c.chart y ≠ x from fun h => hne
    ((c.chart.left_inv hy').symm.trans (congrArg _ h)))
    (show φ (c.chart y) ≤ 0 by rwa [show φ (c.chart y) = f y by
      unfold φ; rw [Function.comp_apply,c.chart.left_inv hy']])

theorem strictify (D : SmoothInitialData M) (hi : (𝓡∂ 3).IsInteriorPoint p) (hf : C∞ f)
    (hr : mvfderiv (I:=𝓡∂ 3) f p ≠ 0) :
    ∃ g : M → ℝ, C∞ g ∧ g p = f p ∧ mvfderiv (I:=𝓡∂ 3) g p ≠ 0 ∧
      D.levelMeanCurvature g p = D.levelMeanCurvature f p ∧
      ∀ᶠ y in 𝓝 p, f y ≤ 0 → y ≠ p → g y < 0 := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have h := strictify_chart D (c.chart.map_source hp) hf
  rw [c.chart.left_inv hp] at h
  exact h hr

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
