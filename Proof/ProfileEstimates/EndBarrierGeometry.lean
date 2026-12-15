module

public import ProfileEstimates.OuterSphereBarrier
public import JSPPenrose.EllipticCoordinateOperator

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace JSPPenrose.FixedProfileJet

open Elliptic Matrix MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ContDiff Matrix.Norms.Elementwise Manifold

/-- A positive semidefinite principal matrix has nonnegative contraction
against any matrix sufficiently close to the identity. The estimate is
uniform in the principal matrix, including degenerate ones. -/
theorem nonneg_contraction_near_identity (A H : CovariantTensor) (hA : A.PosSemidef)
    (hH : ‖H - 1‖ ≤ 1 / 3) : 0 ≤ ∑ i, ∑ k, A i k * H i k := by
  let e : SpatialIndex → CartesianPoint := fun i => Pi.single i (1 : ℝ)
  have he (i k : SpatialIndex) : e i ⬝ᵥ A *ᵥ e k = A i k := by
    simp only [e, single_dotProduct, one_mul, Matrix.mulVec_single_one, Matrix.col_apply]
  have hsym (i k : SpatialIndex) : A k i = A i k := by
    simpa only [star_trivial] using hA.isHermitian.apply i k
  have hedge (i k : SpatialIndex) : |A i k| ≤ (A i i + A k k) / 2 := by
    have h₁ := hA.dotProduct_mulVec_nonneg (e i + e k)
    have h₂ := hA.dotProduct_mulVec_nonneg (e i - e k)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, he, hsym i k] at h₁ h₂
    exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩
  have herr (i k : SpatialIndex) : -(A i i + A k k) / 6 ≤ A i k * (H i k - (1 : CovariantTensor) i k) := by
    have habs : |H i k - (1 : CovariantTensor) i k| ≤ 1 / 3 :=
      (Matrix.norm_apply_le_norm (H - 1)).trans hH
    have hs := mul_le_mul (hedge i k) habs (abs_nonneg _) ((abs_nonneg _).trans (hedge i k))
    have hl := neg_abs_le (A i k * (H i k - (1 : CovariantTensor) i k))
    rw [abs_mul] at hl
    linarith only [hs, hl]
  have hall := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ => herr i k
  simp only [Fin.sum_univ_three] at hall ⊢
  norm_num [Matrix.one_apply] at hall
  linarith only [hall]

/-- The drift induced in the end coordinates by taking the covariant
Hessian with the given principal matrix. -/
def connectionDrift (g S : TensorField) (x : SpatialPoint) : SpatialPoint :=
  WithLp.toLp 2 (fun k => ∑ i, ∑ j, S x i j * coordinateChristoffel g x k i j)

theorem end_operator_eq_contraction (g S : TensorField) (c f : SpatialPoint → ℝ)
    (x : SpatialPoint) (hf : ContDiffAt ℝ 2 f x) :
    nondivOperator (fun y => matrixCLM (S y)) (connectionDrift g S) c f x =
      -(∑ i, ∑ j, S x i j * coordinateHessian g f x i j) + c x * f x := by
  rw [nondivOperator, traceHessian_matrixCLM, fderiv_eq_sum_partial]
  simp_rw [← secondPartial_eq_fderiv_fderiv hf]
  simp only [connectionDrift, WithLp.ofLp_toLp, coordinateHessian, mul_sub, Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum]
  have hperm : (∑ k, ∑ i, ∑ j, (S x i j * coordinateChristoffel g x k i j) * JSPPenrose.partialDerivative k f x) =
      ∑ i, ∑ j, ∑ k, S x i j * (coordinateChristoffel g x k i j * JSPPenrose.partialDerivative k f x) := by
    simp_rw [mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [hperm]
  ring

/-- Asymptotic flatness supplies a single exterior radius for every
positive semidefinite graph principal, including ones with small least
eigenvalue. No loss due to graph slope enters the radius choice. -/
theorem eventually_end_barrier_geometry
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (chart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : chart.HasRequiredDecay data) :
    ∃ r > (0 : ℝ), ∀ x : SpatialPoint, r < ‖x‖ →
      (∀ i k, |(chart.metricInCoordinates data x)⁻¹ i k| ≤ 2) ∧
      ∀ S : TensorField, (S x).PosSemidef →
        nondivOperator (fun y => matrixCLM (S y)) (connectionDrift (chart.metricInCoordinates data) S)
          (fun _ => 0) quadraticRadius x ≤ 0 := by
  let g := chart.metricInCoordinates data
  obtain ⟨r₁, hr₁, hinv⟩ := chart.exists_radius_inverseMetric_bound data hdecay
  have hdiff := (chart.quadraticRadiusHessian_sub_metric_and_radius_tensor_tendsto_zero data hdecay).1
  have hg := (chart.metricInCoordinates_tendsto_one data hdecay).sub_const (1 : CovariantTensor)
  have hsmall : ∀ᶠ x in cocompact SpatialPoint, ‖coordinateHessian g quadraticRadius x - 1‖ ≤ 1 / 3 := by
    have hm : Tendsto (fun x => ‖g x - 1‖) (cocompact SpatialPoint) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using hg.norm
    filter_upwards [hdiff.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6),
      hm.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 6)] with x h₁ h₂
    have htriangle := norm_add_le (coordinateHessian g quadraticRadius x - g x) (g x - 1)
    rw [sub_add_sub_cancel] at htriangle
    linarith only [htriangle, h₁, h₂]
  obtain ⟨K, hK, haway⟩ := mem_cocompact.mp hsmall
  obtain ⟨r₂, _, hr₂⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨max r₁ r₂, hr₁.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  refine ⟨fun i k => (Matrix.norm_apply_le_norm _).trans (hinv x ((le_max_left ..).trans_lt hx)), ?_⟩
  intro S hS
  have hH := haway (show x ∉ K from fun hh => (not_le_of_gt ((le_max_right ..).trans_lt hx)) (hr₂ x hh))
  rw [end_operator_eq_contraction _ _ _ _ _ ((quadraticRadius_contDiff.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).contDiffAt)]
  simpa only [zero_mul, add_zero, neg_nonpos] using nonneg_contraction_near_identity (S x) _ hS hH

/-- For any member of the graph family solving the homogeneous first
equation on the end annulus, a single bound for its inner-sphere values
gives the strict outer height on every sufficiently large truncation. -/
theorem eventually_AF_outer_height
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] (chart : AsymptoticEnd M) (data : SmoothInitialData M)
    (hdecay : chart.HasRequiredDecay data) (scale epsilon B : ℝ) (hscale : 0 < scale)
    (hepsilon : 0 < epsilon) (hB : 0 ≤ B) :
    let g := chart.metricInCoordinates data
    ∀ᶠ R : ℝ in atTop, ∀ (S : TensorField) (c f : SpatialPoint → ℝ),
      ContinuousOn f (outerShell R) → (∀ y, ‖y‖ = R / 2 → |f y| ≤ B) →
      (∀ y, ‖y‖ = R → f y = 0) →
      (∀ y, R / 2 < ‖y‖ → ‖y‖ < R →
        (S y).PosSemidef ∧ 0 < c y ∧ ContDiffAt ℝ 2 f y ∧
          (∑ i, ∑ k, S y i k * coordinateHessian g f y i k) = c y * f y) →
      ∀ (x : SpatialPoint) (j : Input) (L : SpatialPoint →L[ℝ] ℝ), ‖x‖ = R →
      HasFDerivWithinAt f L (outerShell R) x →
      (∀ i, j.2.2.1 i = L (spatialDirection i)) → j.1 = 0 →
      Real.sqrt (slopeNormSq (g x)⁻¹ j) ≤ 20 * B / R ∧
        -epsilon / 2 < height (g x)⁻¹ scale hscale j ∧ height (g x)⁻¹ scale hscale j ≤ 0 := by
  intro g
  obtain ⟨r, hr, hgeometry⟩ := eventually_end_barrier_geometry chart data hdecay
  filter_upwards [eventually_outer_shell_height scale epsilon B hscale hepsilon hB,
    eventually_gt_atTop (2 * r)] with R hbarrier hR
  intro S c f hf hi ho heq x j L hx hL hj hz
  have hxR : r < ‖x‖ := by linarith only [hx, hR, hr]
  apply hbarrier (fun y => matrixCLM (S y)) (connectionDrift g S) c f hf hi ho _ x (g x)⁻¹ j L hx hL
    (hgeometry x hxR).1 hj hz
  intro y hy houter
  obtain ⟨hS, hc, hf2, hsolve⟩ := heq y hy houter
  have hyR : r < ‖y‖ := by linarith only [hy, hR]
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hS.isHermitian, ?_, hc, hf2, ?_,
    (hgeometry y hyR).2 S hS⟩
  · intro v
    rw [real_inner_comm, matrixCLM, Matrix.inner_toEuclideanCLM]
    exact hS.dotProduct_mulVec_nonneg _
  · rw [end_operator_eq_contraction g S c f y hf2, hsolve, neg_add_cancel]

end JSPPenrose.FixedProfileJet
