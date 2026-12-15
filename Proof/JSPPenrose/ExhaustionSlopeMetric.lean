import JSPPenrose.ExhaustionEndRegular

/-! Uniform transfer from coordinate derivatives to physical tangent norms in either asymptotic chart. -/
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
theorem physical_slope_bound (e : SmoothCoordinateChart M) (F : M → ℝ)
    {x : SpatialPoint} (hx : x ∈ e.chart.target)
    (hg : ‖Elliptic.matrixCLM (e.metricInCoordinates data x)⁻¹ - 1‖ ≤ 1)
    (hf : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (e.chart.symm x)) :
    data.tangentNorm (e.chart.symm x) (data.gradient F (e.chart.symm x)) ≤
      2 * ‖fderiv ℝ (F ∘ e.chart.symm) x‖ := by
  let A := coordinatePrincipal (e.metricInCoordinates data) x
  let v := _root_.gradient (F ∘ e.chart.symm) x
  have hv : ‖v‖ = ‖fderiv ℝ (F ∘ e.chart.symm) x‖ :=
    (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
  have hn : ‖A‖ ≤ 2 := by
    calc
      ‖A‖ = ‖(A-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖A-1‖ + ‖(1 : SpatialPoint →L[ℝ] SpatialPoint)‖ := norm_add_le _ _
      _ ≤ 2 := by
        change ‖A-1‖ ≤ 1 at hg
        simp only [norm_one]
        linarith
  rw [← hv]
  apply le_of_sq_le_sq _ (by positivity)
  rw [e.gradientNorm_sq_eq_coordinate_inner_at data F hx hf]
  calc
    ⟪A v, v⟫ ≤ ‖A v‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    _ ≤ (2 * ‖v‖) * ‖v‖ := mul_le_mul_of_nonneg_right
      ((A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg v))) (norm_nonneg v)
    _ ≤ (2 * ‖v‖)^2 := by nlinarith [sq_nonneg ‖v‖]

omit [T2Space M] in
theorem physical_slope_far (e : SmoothCoordinateChart M)
    (he : e ∈ ({P.c,P.b} : Set (SmoothCoordinateChart M))) :
    ∃ r > (0:ℝ), ∀ x : SpatialPoint, r < ‖x‖ → x ∈ e.chart.target ∧
      ∀ F : M → ℝ, MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ,ℝ) F (e.chart.symm x) →
        data.tangentNorm (e.chart.symm x) (data.gradient F (e.chart.symm x)) ≤
          2 * ‖fderiv ℝ (F ∘ e.chart.symm) x‖ := by
  obtain ⟨S,hs,out⟩ := mem_cocompact.mp ((P.end_conditions e he).1.and
    (P.end_normalization e he (by norm_num : (0:ℝ)<1)))
  obtain ⟨r,hr,bound⟩ := hs.isBounded.exists_pos_norm_le
  refine ⟨r,hr,?_⟩
  intro x hx
  obtain ⟨a,b,_⟩ := out (show x ∉ S from fun h => (bound x h).not_gt hx)
  exact ⟨a,fun F hf => physical_slope_bound e F a b hf⟩

end JSPPenrose.FixedProfileJet.ExhaustionData
