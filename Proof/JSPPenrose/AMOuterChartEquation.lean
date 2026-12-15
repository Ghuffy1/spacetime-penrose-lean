import JSPPenrose.AMOuterChartBackground
import JSPPenrose.AMOuterGradOp

/-! Transfer of the intrinsic equation to a normalized coordinate patch. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
namespace JSPPenrose.AMOuter.Chart
open Bundle Filter Manifold Set
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

variable {D : SmoothInitialData M} {u : M → ℝ} {p : M} {ν m : ℝ}
    {c : SmoothCoordinateChart M} {x : SpatialPoint}
open Curvature

open SmoothInitialData

def components (c : SmoothCoordinateChart M) (A : IntrinsicTensorField M) (x : SpatialPoint) : V₂ :=
  fun i j => c.tensorComponents A x i j

theorem components_entry (hx : x ∈ c.chart.target) (A : IntrinsicTensorField M)
    (i j : SpatialIndex) :
    components c A x i j = A (c.chart.symm x) (c.coordinateVector i (c.chart.symm x))
      (c.coordinateVector j (c.chart.symm x)) := by
  rw [c.coordinateVector_in_chart i hx, c.coordinateVector_in_chart j hx]
  rfl

theorem hess_components (D : SmoothInitialData M)
    (hx : x ∈ c.chart.target) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    hess (u ∘ c.chart.symm) x -
        gammaAt (background c D) x (grad (u ∘ c.chart.symm) x) =
      components c (D.hessianTensor u) x := by
  ext i j
  rw [components_entry hx, c.hessianTensor_eq_coordinates D u hu i j hx, Pi.sub_apply, Pi.sub_apply,
    hess_sym (scalar_germ hx hu) i j]
  rfl

theorem weight (D : SmoothInitialData M)
    (hx : x ∈ c.chart.target) (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) :
    Wsq (invAt (background c D) x) (grad (u ∘ c.chart.symm) x) =
      D.jangWeight u (c.chart.symm x) ^ 2 := by
  have hw : D.jangWeight u (c.chart.symm x) ^ 2 =
      1 + D.tangentNorm (c.chart.symm x) (D.gradient u (c.chart.symm x)) ^ 2 :=
    Real.sq_sqrt (by positivity)
  rw [hw, D.tangentNorm_sq, D.gradient_pairing, c.gradient_eq_coordinates D u hu hx, Wsq, bil]
  simp only [map_sum, map_smul, smul_eq_mul,
    c.coordinateVector_derivative _ hx (hu.mdifferentiableAt (by simp))]
  rw [d₁_comm]
  rfl

theorem axial_tensor (D : SmoothInitialData M) (hx : x ∈ c.chart.target)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (A : IntrinsicTensorField M) :
    d₂ (ot (mv (invAt (background c D) x) (grad (u ∘ c.chart.symm) x))
      (mv (invAt (background c D) x) (grad (u ∘ c.chart.symm) x))) (components c A x) =
      A (c.chart.symm x) (D.gradient u (c.chart.symm x)) (D.gradient u (c.chart.symm x)) := by
  rw [c.gradient_eq_coordinates D u hu hx]
  change d₂ (ot (coordinateGradient (c.metricInCoordinates D) (u ∘ c.chart.symm) x)
    (coordinateGradient (c.metricInCoordinates D) (u ∘ c.chart.symm) x)) (components c A x) = _
  simp only [d₂, d₁, ot, Pi.smul_apply, smul_eq_mul, components_entry hx, map_sum,
    _root_.sum_apply, map_smul, _root_.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem projected (D : SmoothInitialData M) (hx : x ∈ c.chart.target)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u) (A : IntrinsicTensorField M) :
    d₂ (graphInv (invAt (background c D) x) (grad (u ∘ c.chart.symm) x)) (components c A x) =
      D.intrinsicTrace A (c.chart.symm x) -
      A (c.chart.symm x) (D.gradient u (c.chart.symm x)) (D.gradient u (c.chart.symm x)) /
        D.jangWeight u (c.chart.symm x) ^ 2 := by
  rw [graphInv, d₂_sub_left, d₂_smul_left, axial_tensor D hx hu, weight D hx hu,
    div_eq_mul_inv, mul_comm (_⁻¹), c.intrinsicTrace_eq_coordinates D A hx]
  rfl

theorem solution (hx : x ∈ c.chart.target)
    (hu : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u)
    (he : D.regularizedJang D.secondFundamentalForm m u (c.chart.symm x) +
      ν * D.laplacian u (c.chart.symm x) = 0) :
    SolutionAt (background c D) (u ∘ c.chart.symm) ν m x := by
  have hw := D.jangWeight_pos u (c.chart.symm x)
  refine ⟨inv_sym D hx, (weight D hx hu).symm ▸ sq_pos_of_pos hw, ?_⟩
  unfold chartPDE solves
  rw [hess_components D hx hu, baseOp, d₂_add_left, d₂_smul_left, weight D hx hu,
    Real.sqrt_sq hw.le, projected D hx hu]
  have ht : tensorAt (background c D) x = components c D.secondFundamentalForm x := rfl
  have hl : d₂ (invAt (background c D) x) (components c (D.hessianTensor u) x) =
      D.laplacian u (c.chart.symm x) := (c.intrinsicTrace_eq_coordinates D _ hx).symm
  rw [ht, projected D hx hu, hl]
  have h := Gradient.eqn he
  unfold Gradient.L Gradient.forcing jangTensorTrace at h
  change D.laplacian u (c.chart.symm x) - _ + _ = _
  simp only [Function.comp_apply]
  linarith only [h]

end JSPPenrose.AMOuter.Chart
