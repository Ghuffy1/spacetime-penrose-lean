module

public import TraceCoefficientModulus
import all JSPPenrose.PhysicalEllipticity
import all ProfileEstimates.UniformProfileRegularity

/-! Quantitative hypotheses for the local nondivergence estimates. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter Set Metric Manifold SmoothCoordinateChart FixedProfileJet CoupledWarp GradientPhase Matrix
open scoped Topology ContDiff Manifold Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The coercivity constant for the frozen, unweighted quadratic form in the
Calderón–Zygmund estimate depends only on the lapse scale and value bounds. -/
theorem uniform_trace_quadratic_lower (scale floor ceiling : ℝ) (hs : 0 < scale) :
    ∃ ell > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (f Z : SpatialPoint → ℝ) (y : SpatialPoint), y ∈ c.chart.target →
      ‖Elliptic.matrixCLM (c.metricInCoordinates data y)⁻¹-1‖ ≤ 1/2 →
      floor ≤ c.profileHeightInChart data scale hs Z f y → Z y ≤ ceiling →
      let A : CovariantTensor := fun i j => chartHeightAxial c data scale hs Z f y i j
      ∀ v : SpatialPoint, ell*‖v‖^2 ≤ A.toQuadraticForm' v.ofLp := by
  obtain ⟨k,hk,_,_,_,_,hrel⟩ := uniform_slope_equation_coefficients (M:=M)
    scale floor ceiling 0 2 0 hs le_rfl (by norm_num) le_rfl
  refine ⟨k/2,half_pos hk,?_⟩
  intro c data f Z y hy hnear hfl hce A v
  have hrel' := (hrel c data f Z (fun _ => 0) 0 0 y hy (by norm_num)
    (near_metric_diagonal hnear) (by simp) hfl hce (by simp)).2.2
  have hform : A.toQuadraticForm' v.ofLp = v.ofLp ⬝ᵥ A *ᵥ v.ofLp := by
    simp [Matrix.toQuadraticForm',Matrix.toLinearMap₂'_apply']
  rw [hform]
  calc (k/2)*‖v‖^2 = k*((1/2:ℝ)*‖v‖^2) := by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left (near_metric_lower hnear v) hk.le).trans (hrel' v.ofLp).1

/-- The actual first trace matrix meets the entrywise smallness and coercivity
conditions for any requested positive perturbation tolerance. Each radius is
fixed before the solution and before the choice of a freezing center. -/
theorem uniform_frozen_trace_matrices
    (scale floor ceiling Hf Hz α β : ℝ) (hs : 0 < scale) (hα : 0 < α) (hβ : 0 < β) :
    ∃ ell > (0:ℝ), ∀ (c : SmoothCoordinateChart M) (data : SmoothInitialData M)
      (V : Set SpatialPoint), IsCompact V → V ⊆ c.chart.target → ∀ δ, 0 < δ →
    ∃ r > (0:ℝ), ∀ (W : Set SpatialPoint) (f Z : SpatialPoint → ℝ), W ⊆ V →
      (∀ x ∈ W, ‖Elliptic.matrixCLM (c.metricInCoordinates data x)⁻¹-1‖ ≤ 1/2 ∧
        floor ≤ c.profileHeightInChart data scale hs Z f x ∧ Z x ≤ ceiling) →
      (∀ x ∈ W, ∀ y ∈ W, dist x y < r →
        ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤ Hf*(dist x y)^α ∧ |Z x-Z y| ≤ Hz*(dist x y)^β) →
      let A : TensorField := fun y i j => chartHeightAxial c data scale hs Z f y i j
      ∀ x ∈ W, (∀ v : SpatialPoint, ell*‖v‖^2 ≤ (A x).toQuadraticForm' v.ofLp) ∧
        ∀ y ∈ W, dist y x < r → ∀ i j, |A y i j-A x i j| ≤ δ*ell := by
  obtain ⟨ell,he,hlower⟩ := uniform_trace_quadratic_lower (M:=M) scale floor ceiling hs
  refine ⟨ell,he,?_⟩
  intro c data V hV hVt δ hδ
  obtain ⟨r,hr,hsmall⟩ := chart_axial_matrix_freezes_uniformly scale floor ceiling Hf Hz α β hs
    hα hβ c data V hV hVt (mul_pos hδ he)
  refine ⟨r,hr,?_⟩
  intro W f Z hWV hg hmod A x hx
  obtain ⟨hn,hfl,hce⟩ := hg x hx
  refine ⟨hlower c data f Z x (hVt (hWV hx)) hn hfl hce,?_⟩
  intro y hy hd i j
  have h := (hsmall W f Z hWV hg hmod y hy x hx hd).1.le
  exact ((A y-A x).norm_apply_le_norm (i:=i) (j:=j)).trans h

end JSPPenrose.FixedAxisFreezing
