import JSPPenrose.EndScaledCurvature

/-! The metric, volume density and curvature bounds used by the scale-dependent affine approximation are uniform along either end. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open MeasureTheory Metric Filter Set
open EllipticPdes.Sobolev EllipticPdes.Regularity JSPPenrose.NonlinearEvans
open scoped Topology ContDiff RealInnerProductSpace ENNReal NNReal Matrix.Norms.Elementwise

open Bundle Manifold CoupledWarp ProfileHomotopy SmoothCoordinateChart
open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}

open OuterAtlas ManifoldMixedGraph FixedAxisFreezing ChartComparison
variable [T2Space M]
variable (P : ExhaustionData data)

open CompactFlatHessian IntrinsicFixedProfileSecondMap PreparedHolderProblem


open Bornology

omit [T2Space M] in
theorem end_normalization (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) {a : ℝ} (ha : 0 < a) :
    let g := e.metricInCoordinates data
    ∀ᶠ y in cocompact SpatialPoint, ‖Elliptic.matrixCLM (g y)⁻¹-1‖ ≤ a ∧
      (∀ i, g y i i ≤ 2) ∧ e.volumeDensity data y ∈ Icc (1/2:ℝ) 2 := by
  intro g
  have h := (P.end_conditions e he).2.tendsto_zero P.geom.positive_rate
  have h1 : Tendsto g (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [sub_add_cancel,zero_add] using h.add_const (1:CovariantTensor)
  have hscalar : ContinuousAt (Ring.inverse : ℝ → ℝ) ((1 : CovariantTensor).det) := by
    have heq : (Ring.inverse : ℝ → ℝ) = Inv.inv := by
      funext x
      exact Ring.inverse_eq_inv x
    rw [Matrix.det_one, heq]
    exact continuousAt_inv₀ (show (1 : ℝ) ≠ 0 by norm_num)
  have hi : Tendsto (fun y => (g y)⁻¹) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,inv_one] using
      (continuousAt_matrix_inv (1:CovariantTensor) hscalar).tendsto.comp h1
  have op : Tendsto (fun y => Elliptic.matrixCLM (g y)⁻¹) (cocompact SpatialPoint) (𝓝 1) := by
    have op1 : RegularizedNorm.matrixOperatorMap (1:CovariantTensor) = 1 := by
      change Elliptic.matrixCLM 1 = 1
      simp [Elliptic.matrixCLM]
    rw [← op1]
    exact (RegularizedNorm.matrixOperatorMap.continuous.tendsto _).comp hi
  have det : Tendsto (fun y => (g y).det) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,id_eq,Matrix.det_one] using
      (continuous_id.matrix_det.tendsto (1:CovariantTensor)).comp h1
  have vol : Tendsto (e.volumeDensity data) (cocompact SpatialPoint) (𝓝 1) := by
    simpa only [Function.comp_def,Real.sqrt_one,g] using!
      (Real.continuous_sqrt.tendsto 1).comp det
  filter_upwards [op.eventually (ball_mem_nhds _ ha), h.norm.eventually_lt_const
    (by rw [norm_zero]; norm_num : ‖(0:CovariantTensor)‖ < 1),
    vol.eventually (Icc_mem_nhds (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)<2))]
    with y ho hm hv
  refine ⟨by simpa only [dist_eq_norm] using ho.le,?_,hv⟩
  intro i
  have v : |g y i i - 1| ≤ 1 := by
    have u : ‖(g y - 1) i i‖ ≤ 1 := (Matrix.norm_apply_le_norm _).trans hm.le
    simpa only [Matrix.sub_apply,Matrix.one_apply_eq,Real.norm_eq_abs] using u
  linarith only [(abs_le.mp v).2]

theorem end_ricci_bound (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    ∀ᶠ y in cocompact SpatialPoint, ∀ i j, |coordinateRicci (e.metricInCoordinates data) y i j| ≤ 1 := by
  obtain ⟨r,_,reg⟩ := P.exterior_region e he
  have h := EndBarrier.rescaled_ricci e data P.rate r P.geom.positive_rate
    (fun _ hy => (reg _ hy).1) (P.end_conditions e he).2
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  have he' := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
  filter_upwards [he'.norm.eventually_lt_const (by simp : ‖(0:ℝ)‖ < 1),tendsto_norm_cocompact_atTop.eventually_gt_atTop 1]
    with y hv hy
  have hlt : |‖y‖^2 * coordinateRicci (e.metricInCoordinates data) y i j| < 1 := hv
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hlt
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (n:=2) hy.le)).trans hlt.le

end JSPPenrose.FixedProfileJet.ExhaustionData
