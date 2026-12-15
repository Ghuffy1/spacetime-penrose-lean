import JSPPenrose.AMOuterSlabBound
import JSPPenrose.AMOuterMinPanels

/-! Uniform two-sided capillary inequalities for each sample on a smaller chart ball. -/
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

open Chart Curvature Curvature.Pinning Curvature.Pinning.Slab
variable {x y : SpatialPoint} {r A : ℝ} {n : ℕ}

theorem positive_near {H : Background} (hn : Normalized H x) :
    ∀ᶠ y in 𝓝 x, Positive (invAt H y) := by
  have he : invAt H x = eye := funext fun i => funext fun j => hn.orth i j
  have hm : Tendsto (invAt H) (𝓝 x) (𝓝 eye) := by
    rw [← he,tendsto_pi_nhds]
    exact fun i => tendsto_pi_nhds.mpr fun j => (hn.metric i j).smooth.continuousAt
  have hp : Higher.coercive eye 1 := fun v => by rw [bil_eye,one_mul]
  filter_upwards [hm.eventually (Higher.coercive_near hp zero_lt_one)] with y hy v
  exact (zero_mul _).symm.trans_le (hy v)

theorem chart_operator (D : SmoothInitialData M) (hy : y ∈ c.chart.target)
    (hu : C∞ u) (ν : ℝ) :
    d₂ (baseOp (invAt (background c D) y) (Curvature.grad (u ∘ c.chart.symm) y) ν)
      (Curvature.hess (u ∘ c.chart.symm) y - gammaAt (background c D) y (Curvature.grad (u ∘ c.chart.symm) y)) =
    Gradient.L D u ν u (c.chart.symm y) := by
  have hw := D.jangWeight_pos u (c.chart.symm y)
  rw [hess_components D hy hu,baseOp,d₂_add_left,d₂_smul_left,Chart.weight D hy hu,
    Real.sqrt_sq hw.le,projected D hy hu]
  have hl : d₂ (invAt (background c D) y) (components c (D.hessianTensor u) y) =
      D.laplacian u (c.chart.symm y) := (c.intrinsicTrace_eq_coordinates D _ hy).symm
  rw [hl,Gradient.L]
  change D.laplacian u (c.chart.symm y) - _ + _ = _
  ring

theorem chart_lower (hy : y ∈ c.chart.target)
    (hp : Positive (invAt (background c D) y))
    (hu : C∞ u) (hν : 0 ≤ ν) (hv : ν*D.jangWeight u (c.chart.symm y)^3 ≤ 1)
    (hl : -A * D.jangWeight u (c.chart.symm y) ≤ Gradient.L D u ν u (c.chart.symm y)) :
    Lower (background c D) (u ∘ c.chart.symm) ν A y := by
  refine ⟨scalar_germ hy hu,hp,inv_sym D hy,hν,?_,?_⟩
  · rwa [Chart.weight D hy hu,Real.sqrt_sq (D.jangWeight_pos _ _).le]
  · rwa [Chart.weight D hy hu,Real.sqrt_sq (D.jangWeight_pos _ _).le,chart_operator D hy hu]

theorem Sample.double_lower [SigmaCompactSpace M] (s : Sample D K c x r A E ε n) (h : Domain D K c x r)
    (he : ε ≤ 1) (hy : y ∈ closedBall x r) (hp : Positive (invAt (background c D) y)) :
    DoubleLower (background c D) s.field s.ν (A+3) y := by
  have ht := h.core y hy
  have hw := D.jangWeight_pos s.u (c.chart.symm y)
  have hv := (s.approx.visc3 _ (interior_subset ht)).trans (show (1:ℝ)/4 ≤ 1 by norm_num)
  have hi := abs_le.mp (s.bounded (c.chart.symm y) (mem_image_of_mem _ hy)).1
  have hh := (s.approx.equation _ ht).bound (s.approx.force_le he _)
  refine ⟨chart_lower (h.chart hy) hp s.approx.smooth s.approx.visc.le hv ?_,
    chart_lower (h.chart hy) hp s.approx.smooth.neg s.approx.visc.le ?_ ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hi.1]) hw.le) hh.1
  · simpa only [Pi.neg_def,Gradient.weight_neg D _ s.approx.smooth] using hv
  · simp only [Pi.neg_def,Gradient.weight_neg D _ s.approx.smooth,Gradient.L_neg D _ s.approx.smooth]
    linarith only [hh.2,mul_le_mul_of_nonneg_right hi.2 hw.le]

end Minimum
end AMOuter
end JSPPenrose.FixedProfileJet.ExhaustionData
