import JSPPenrose.FlowChartStep
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-! Transfer of time derivatives from a spatial chart and uniqueness on common time intervals. -/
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

lemma coordinate_curve {f : ℝ → SpatialPoint} {t : ℝ} (ht : f t ∈ c.chart.target)
    (h : HasDerivAt f (c.vectorInCoordinates V (f t)) t) :
    HasMFDerivAt 𝓘(ℝ,ℝ) (𝓡∂ 3) (c.chart.symm ∘ f) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V (c.chart.symm (f t)))) := by
  have h₀ := h.hasFDerivAt.hasMFDerivAt
  have ht' := c.chart_differentiable.mdifferentiableAt_symm ht
  apply (ht'.hasMFDerivAt.comp t h₀).congr_mfderiv
  have he : c.inverseDifferential (f t) ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (c.vectorInCoordinates V (f t)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (V (c.chart.symm (f t))) := by
    rw [ContinuousLinearMap.comp_toSpanSingleton,
      ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      c.inverseDifferential_vectorInCoordinates V ht]
  simpa +instances only [SmoothCoordinateChart.inverseDifferential] using! he

def Walk (V : SpatialVectorField M) (x : M) (δ : ℝ) (γ : ℝ → M) : Prop :=
  γ 0 = x ∧ IsMIntegralCurveOn (I := 𝓡∂ 3) γ V (Ioo (-δ) δ)

lemma walk_agree [T2Space M] (hn : ∀ p : M, (𝓡∂ 3).IsInteriorPoint p) (hV : Regular V)
    {γ η : ℝ → M} {x : M} {δ δ' t : ℝ}
    (h : Walk V x δ γ) (h' : Walk V x δ' η) (ht : |t| < δ) (ht' : |t| < δ') :
    γ t = η t := by
  have ha := lt_min ht ht'
  have hb := (abs_nonneg t).trans_lt ha
  have hu : (0:ℝ) ∈ Ioo (-(min δ δ')) (min δ δ') := ⟨neg_neg_of_pos hb,hb⟩
  exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff hu (fun _ _ => hn _)
    ((show ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (V x)) from hV).of_le (by simp))
    (h.2.mono (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)))
    (h'.2.mono (Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)))
    (h.1.trans h'.1.symm) (abs_lt.mp ha)

end Robinson.SmoothFlow

end JSPPenrose.FixedProfileJet.ExhaustionData
