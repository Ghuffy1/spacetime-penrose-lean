import JSPPenrose.AMOuterMinRays

/-! Continuity of the tangent trace along converging cuts at interior interface points. -/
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
variable {Λ : ℕ → Set M} {q : ℕ → M} {F₀ : ℕ → M → ℝ}

theorem BinaryLimit.traces [SigmaCompactSpace M] (hl : BinaryLimit D E Λ)
    (hi : (𝓡∂ 3).IsInteriorPoint p) (hΛ : ∀ n, Optimal D (Λ n))
    (hf : RegularInterface D E p f)
    (hq : Tendsto q atTop (𝓝 p)) (hF : ∀ n, RegularInterface D (Λ n) (q n) (F₀ n)) :
    Lim (fun n => D.levelTensorTrace (F₀ n) (q n)) (D.levelTensorTrace f p) := by
  obtain ⟨K,c,x,r,hx,B,A,_,m,hm,H⟩ := domain_at D hi
  subst p
  have ht := c.chart.map_target B.center
  have hc : Tendsto (c.chart ∘ q) atTop (𝓝 x) := by
    simpa only [c.chart.right_inv B.center] using (c.chart.continuousAt ht).tendsto.comp hq
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra hh
  obtain ⟨j,hj,h⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hh).and_eventually (hq.eventually (c.chart.open_source.mem_nhds ht)))
  let z := (c.chart ∘ q) ∘ j
  have hy (n) : z n ∈ c.chart.target := c.chart.map_source (h n).2
  have hz (n) : c.chart.symm (z n) = q (j n) := c.chart.left_inv (h n).2
  have hr (n) : RegularInterface D (Λ (j n)) (c.chart.symm (z n)) (F₀ (j n)) := by
    rw [hz]
    exact hF _
  have hj' := hj.tendsto_atTop
  obtain ⟨i,_,g,hg,hg'⟩ := rays_limit B H hm (hl.subseq hj') (fun n => hΛ _)
    (hc.comp hj') hy hr
  rw [(hg.nested hi hf Subset.rfl).trace D] at hg'
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hg' ε he).exists
  apply (h (i n)).1
  change dist (D.levelTensorTrace (F₀ (j (i n))) (c.chart.symm (z (i n)))) _ < ε at hn
  rwa [hz] at hn

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
