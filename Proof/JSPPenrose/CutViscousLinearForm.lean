module
public import JSPPenrose.IntrinsicScalarEnergy
public import JSPPenrose.StronglyMonotoneInverse

/-! Viscous and capillary terms on the actual closed-cut energy space. -/
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1
open Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
local instance cutViscousMeasurableSpace : MeasurableSpace M := borel M
local instance cutViscousBorelSpace : BorelSpace M := ⟨rfl⟩

def cutViscousLinearForm (data : SmoothInitialData M) {domain : Set M} (hc : IsCompact (closure domain))
    (viscosity capillarity : ℝ) :
    IntrinsicH1 data domain hc →L[ℝ] IntrinsicH1 data domain hc →L[ℝ] ℝ :=
  let values : IntrinsicH1 data domain hc →L[ℝ] IntrinsicH1 data domain hc →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (valueMap data hc) (valueMap data hc)
  viscosity • dirichletForm data hc + capillarity • values

theorem cutViscousLinearForm_bound (data : SmoothInitialData M) {domain : Set M}
    (hc : IsCompact (closure domain)) (viscosity capillarity : ℝ)
    (u : IntrinsicH1 data domain hc) :
    ‖cutViscousLinearForm data hc viscosity capillarity u‖ ≤
      (|viscosity| + |capillarity - viscosity|) * ‖u‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hvalues : |inner ℝ (valueMap data hc u) (valueMap data hc v)| ≤ ‖u‖ * ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (valueMap_norm_le data hc u)
      (valueMap_norm_le data hc v) (norm_nonneg _) (norm_nonneg _))
  rw [Real.norm_eq_abs]
  change |viscosity * dirichletForm data hc u v +
    capillarity * inner ℝ (valueMap data hc u) (valueMap data hc v)| ≤ _
  rw [dirichletForm_apply]
  set h := inner ℝ (valueMap data hc u) (valueMap data hc v)
  rw [show viscosity * (inner ℝ u v - h) + capillarity * h =
    viscosity * inner ℝ u v + (capillarity - viscosity) * h by ring]
  calc
    _ ≤ |viscosity * inner ℝ u v| + |(capillarity - viscosity) * h| := abs_add_le _ _
    _ ≤ |viscosity| * (‖u‖ * ‖v‖) + |capillarity - viscosity| * (‖u‖ * ‖v‖) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hvalues (abs_nonneg _))
    _ = _ := by ring

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
