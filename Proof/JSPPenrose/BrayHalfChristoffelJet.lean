import JSPPenrose.BrayHalfCurvatureJets

/-! Derivative bounds for the Christoffel symbols followed by the curvature flux. -/
noncomputable section
namespace JSPPenrose.BrayHalf.Shell
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace ContDiff
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
variable {U V W K L : Set SpatialPoint} {a b c d m r R T q : ℝ}
  {x y z : SpatialPoint} {f g : SpatialPoint → ℝ}
variable {X Y C t h ρ : ℝ}
open scoped Matrix.Norms.Elementwise
variable {G F : TensorField} {A B ε : ℝ}


theorem christoffel_bound (hG : ContDiffAt ℝ ∞ G x) (hi : ‖(G x)⁻¹‖ ≤ 2)
    (a i j : SpatialIndex) :
    ‖coordinateChristoffel G x a i j‖ ≤ 9 * ‖fderiv ℝ G x‖ := by
  refine (norm_coordinateChristoffel_le (hG.differentiableAt (by simp)) _ _ _).trans ?_
  nlinarith [norm_nonneg (fderiv ℝ G x)]

theorem entry_le_inverse (hi : ‖(G x)⁻¹‖ ≤ 2) (i j : SpatialIndex) :
    ‖(G x)⁻¹ i j‖ ≤ 2 := (Matrix.norm_apply_le_norm _).trans hi

theorem norm_two_products {a b c d u v w z : ℝ}
    (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ v) (hc : ‖c‖ ≤ w) (hd : ‖d‖ ≤ z) :
    ‖a*b+c*d‖ ≤ u*v+w*z := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact add_le_add (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul hc hd (norm_nonneg _) ((norm_nonneg _).trans hc))

theorem norm_sum3 {F : SpatialIndex → ℝ} (h : ∀ i, ‖F i‖ ≤ A) :
    ‖∑ i, F i‖ ≤ 3*A := by
  simpa [Finset.sum_const] using norm_sum_le_of_le Finset.univ (fun i _ => h i)

theorem christoffel_partial (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0)
    (hi : ‖(G x)⁻¹‖ ≤ 2) (a i j k : SpatialIndex) :
    ‖partialDerivative k (fun y => coordinateChristoffel G y a i j) x‖ ≤
      162 * ‖fderiv ℝ G x‖^2 + 9 * ‖iteratedFDeriv ℝ 2 G x‖ := by
  let F : SpatialIndex → SpatialPoint → ℝ := fun l y => (G y)⁻¹ a l * bracket G i j l y
  have he (l : SpatialIndex) := (smooth_entry (contDiffAt_tensor_inverse hG hd)
    a l).differentiableAt (by simp)
  have hF (l : SpatialIndex) : DifferentiableAt ℝ (F l) x := (he l).mul (dbracket hG i j l)
  have hsum : DifferentiableAt ℝ (fun y => ∑ l, F l y) x :=
    DifferentiableAt.fun_sum fun l _ => hF l
  have hp (l : SpatialIndex) : ‖partialDerivative k (F l) x‖ ≤
      36 * ‖fderiv ℝ G x‖ * (3 * ‖fderiv ℝ G x‖) + 2 * (3 * ‖iteratedFDeriv ℝ 2 G x‖) := by
    unfold F
    rw [partialDerivative_mul (he l) (dbracket hG i j l)]
    exact norm_two_products (inverse_entry_partial hG hd hi _ _ _) (bracket_bound hG _ _ _)
      (entry_le_inverse hi _ _) (bracket_partial hG _ _ _ _)
  change ‖partialDerivative k (fun y => (∑ l, F l y)/2) x‖ ≤ _
  rw [partial_half hsum,partialDerivative_sum _ (fun l _ => hF l),norm_div,Real.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_sum3 hp) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem flux_partial (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0)
    (hi : ‖(G x)⁻¹‖ ≤ 2) (k : SpatialIndex) :
    ‖partialDerivative k (fun y => scalarCurvatureFluxVector G y k) x‖ ≤
      11664 * ‖fderiv ℝ G x‖^2 + 324 * ‖iteratedFDeriv ℝ 2 G x‖ := by
  rw [partialDerivative_scalarCurvatureFluxVector hG hd]
  have hp (u v a i j : SpatialIndex) :=
    norm_two_products (inverse_entry_partial hG hd hi k u v) (christoffel_bound hG hi a i j)
      (entry_le_inverse hi u v) (christoffel_partial hG hd hi a i j k)
  refine (norm_sub_le _ _).trans ((add_le_add
    (norm_spatialDoubleSum_le _ (fun i j => hp i j k i j))
    (norm_spatialDoubleSum_le _ (fun i a => hp i k a i a))).trans_eq ?_)
  ring

theorem curvature_remainder (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0)
    (hi : ‖(G x)⁻¹‖ ≤ 2) :
    ‖scalarCurvatureQuadraticRemainder G x‖ ≤ 489888 * ‖fderiv ℝ G x‖^2 := by
  refine (norm_scalarCurvatureQuadraticRemainder_le (by positivity) hi
    (inverse_partial hG hd hi) ?_).trans_eq (by ring)
  intro a i j
  linarith [christoffel_bound hG hi a i j,norm_nonneg (fderiv ℝ G x)]

theorem curvature_bound (hG : ContDiffAt ℝ ∞ G x) (hd : (G x).det ≠ 0)
    (hi : ‖(G x)⁻¹‖ ≤ 2) :
    ‖coordinateScalarCurvature G x‖ ≤ 524880 * ‖fderiv ℝ G x‖^2 +
        972 * ‖iteratedFDeriv ℝ 2 G x‖ := by
  rw [scalarCurvature_eq_divergence_add_remainder hG hd]
  exact (norm_add_le _ _).trans ((add_le_add (norm_sum3 (flux_partial hG hd hi))
    (curvature_remainder hG hd hi)).trans_eq (by ring))

end JSPPenrose.BrayHalf.Shell
