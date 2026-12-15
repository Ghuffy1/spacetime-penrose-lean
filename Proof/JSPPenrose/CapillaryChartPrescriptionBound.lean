import JSPPenrose.PreparedSmoothCapillaryGradient
import JSPPenrose.CompactRotatedCoefficients

/-! A common physical bound for prescribed gradients gives a common
coordinate Lipschitz constant on a compact convex chart region. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ChartComparison
open Set Manifold CoupledWarp
open scoped ContDiff Manifold Topology RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem compact_chart_prescription_increment_bound (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (K : Set SpatialPoint) (compact : IsCompact K) (convex : Convex ℝ K) (nonempty : K.Nonempty)
    (target : K ⊆ c.chart.target) (G : ℝ) (hG : 0 ≤ G) :
    ∃ L ≥ (0 : ℝ), ∀ Z : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ,ℝ) 1 Z →
      (∀ x ∈ K, data.tangentNorm (c.chart.symm x) (data.gradient Z (c.chart.symm x)) ≤ G) →
      ∀ x ∈ K, ∀ y ∈ K, |Z (c.chart.symm x) - Z (c.chart.symm y)| ≤ L * dist x y := by
  let base := c.metricInCoordinates data
  have hpositive (x : SpatialPoint) (hx : x ∈ K) : (base x).PosDef := c.metricInCoordinates_posDef data (target hx)
  have hinverse (x : SpatialPoint) (hx : x ∈ K) : ContDiffAt ℝ 1 (fun y => (base y)⁻¹) x :=
    contDiffAt_tensor_inverse_order 1 ((c.metricInCoordinates_contDiffAt data (target hx)).of_le (by simp))
      (hpositive x hx).det_pos.ne'
  have linear : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have operator : ContinuousOn (coordinatePrincipal base) K :=
    linear.comp_continuousOn (fun x hx => (hinverse x hx).continuousAt.continuousWithinAt)
  obtain ⟨θ,hθ,ell⟩ := Elliptic.exists_uniformlyElliptic_on_compact (coordinatePrincipal base) K
    compact nonempty operator (fun x hx => coordinatePrincipal_symmetric (hpositive x hx))
    (fun x hx v hv => coordinatePrincipal_positive (hpositive x hx) v hv)
  refine ⟨G / Real.sqrt θ,div_nonneg hG (Real.sqrt_nonneg _),?_⟩
  intro Z hZ bounded
  let f := Z ∘ c.chart.symm
  have smooth (x : SpatialPoint) (hx : x ∈ K) : ContDiffAt ℝ 1 f x :=
    c.scalar_contDiffAt_of_contMDiffAt_one Z (target hx) hZ.contMDiffAt
  have slope (x : SpatialPoint) (hx : x ∈ K) : ‖fderiv ℝ f x‖ ≤ G / Real.sqrt θ := by
    let v := _root_.gradient f x
    have normv : ‖v‖ = ‖fderiv ℝ f x‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hθ)).mpr
    apply le_of_sq_le_sq _ hG
    rw [mul_pow,Real.sq_sqrt hθ.le,← normv,mul_comm]
    have eq := c.gradientNorm_sq_eq_coordinate_inner_at data Z (target hx)
      (hZ.contMDiffAt.mdifferentiableAt (by norm_num))
    exact (ell.coercive x hx v).trans (eq ▸ pow_le_pow_left₀ (data.tangentNorm_nonneg _ _) (bounded x hx) 2)
  intro x hx y hy
  simpa only [f,Function.comp_apply,Real.norm_eq_abs,dist_eq_norm] using
    convex.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (smooth z hz).differentiableAt one_ne_zero)
      slope hy hx

end JSPPenrose.ChartComparison
