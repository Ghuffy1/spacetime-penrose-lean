import JSPPenrose.ExhaustionEndGeometry

/-! The squared radius is strictly convex far out on either prepared end. The contraction bound is independent of the graph slope. -/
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

theorem end_scaled_derivative (g : TensorField) {p : ℝ}
    (h : TensorDecay 2 p (fun y => g y - 1)) (hp : 0 < p) :
    Tendsto (fun y => ‖y‖ * ‖fderiv ℝ g y‖) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨C,hC,R,hR,bound⟩ := h
  have hlim : Tendsto (fun x : SpatialPoint => C*‖x‖^(-p)) (cocompact SpatialPoint) (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((tendsto_rpow_neg_atTop hp).comp tendsto_norm_cocompact_atTop).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with x hx
  have h₁ : ‖fderiv ℝ g x‖ ≤ C*‖x‖^(-(p+1)) := by
    simpa only [norm_iteratedFDeriv_one,fderiv_sub_const,Nat.cast_one] using bound 1 (by decide) x hx
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq ?_
  rw [mul_left_comm]
  congr 1
  calc
    _ = ‖x‖^((1:ℝ) + -(p+1)) := by rw [Real.rpow_add (hR.trans hx),Real.rpow_one]
    _ = _ := by ring_nf

theorem convex_radius (e : SmoothCoordinateChart M) (he : e ∈ ({P.c,P.b}:Set (SmoothCoordinateChart M))) :
    let g := e.metricInCoordinates data
    ∃ r > (0:ℝ), ∀ y : SpatialPoint, r < ‖y‖ →
      y ∈ e.chart.target ∧ e.tensorInCoordinates data y = 0 ∧
      ∀ S : CovariantTensor, S.PosSemidef →
        0 ≤ ∑ i, ∑ j, S i j * coordinateHessian g quadraticRadius y i j := by
  intro g
  obtain ⟨r,hr,reg⟩ := P.exterior_region e he
  have d := end_scaled_derivative g (P.end_conditions e he).2 P.geom.positive_rate
  obtain ⟨K,hk,small⟩ := mem_cocompact.mp (d.eventually_lt_const (by norm_num : (0:ℝ)<1/81))
  obtain ⟨R,_,bnd⟩ := hk.isBounded.exists_pos_norm_le
  refine ⟨max r R,hr.trans_le (le_max_left _ _),?_⟩
  intro y hy
  obtain ⟨ht,zero,inv,_⟩ := reg y ((le_max_left ..).trans_lt hy)
  have h : ‖y‖ * ‖fderiv ℝ g y‖ < 1/81 :=
    small (show y ∉ K from fun h => (bnd y h).not_gt ((le_max_right ..).trans_lt hy))
  refine ⟨ht,zero,?_⟩
  intro S hs
  apply nonneg_contraction_near_identity S _ hs
  have diff : DifferentiableAt ℝ g y :=
    (e.metricInCoordinates_contDiffAt data ht).differentiableAt (by simp)
  refine (norm_coordinateHessian_quadraticRadius_sub_one_le diff).trans ?_
  calc
    _ ≤ 27/2 * 2 * ‖fderiv ℝ g y‖ * ‖y‖ := by gcongr
    _ ≤ 1/3 := by linarith only [h]

end JSPPenrose.FixedProfileJet.ExhaustionData
