import JSPPenrose.ExponentialBallComparison
import JSPPenrose.ExhaustionFirstBounds

/-! Slope-independent bounds for the coefficients of the homogeneous capillary trace equation. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise


open CoupledWarp Matrix

theorem flux_range (g : CovariantTensor) (n : ℝ) (hn : 0 < n) (j : Input) :
    fluxWeight g n hn j ∈ Ioc (0:ℝ) (Real.exp 1) := by
  have hden : 1 ≤ denominator g n hn j :=
    le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (le_max_left _ _))
  have h : 1 ≤ Real.sqrt (denominator g n hn j) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hden
  unfold fluxWeight
  exact ⟨div_pos (profileLapse_pos _ _) (one_pos.trans_le h),
    (div_le_self (profileLapse_pos _ _).le h).trans (profileLapse_le_exp_one hn _)⟩

theorem entry_bound (g : CovariantTensor) (hg : g.PosDef) (hg' : ‖g‖ ≤ 2)
    (n : ℝ) (hn : 0 < n) (j : Input) :
    ∀ i k, |tracePrincipal g n hn j i k| ≤ 2 := by
  let A := tracePrincipal g n hn j
  have hA : A.PosSemidef := (tracePrincipal_posDef g hg n hn j).posSemidef
  have hd (i : SpatialIndex) : A i i ≤ 2 := by
    have hc : 0 ≤ correction g n hn j := mul_nonneg
      (div_nonneg (add_nonneg (profileSlope_bounds hn.le _).1 (by norm_num))
        (response_pos g n hn j).le) (sq_nonneg _)
    have he : g i i ≤ 2 := (le_abs_self _).trans
      ((Matrix.norm_apply_le_norm g (i:=i) (j:=i)).trans hg')
    simp only [A,tracePrincipal,Matrix.sub_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,smul_eq_mul]
    exact (sub_le_self _ (mul_nonneg hc (mul_self_nonneg _))).trans he
  let e : SpatialIndex → CartesianPoint := fun i => Pi.single i (1:ℝ)
  have he (i k : SpatialIndex) : e i ⬝ᵥ A *ᵥ e k = A i k := by
    simp only [e,single_dotProduct,one_mul,Matrix.mulVec_single_one,Matrix.col_apply]
  intro i k
  have hsym : A k i = A i k := by simpa only [star_trivial] using hA.isHermitian.apply i k
  have h₁ := hA.dotProduct_mulVec_nonneg (e i + e k)
  have h₂ := hA.dotProduct_mulVec_nonneg (e i - e k)
  simp only [star_trivial,Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,he,hsym] at h₁ h₂
  change |A i k| ≤ 2
  exact abs_le.mpr ⟨by linarith only [h₁,hd i,hd k],by linarith only [h₂,hd i,hd k]⟩

theorem diag_value (S : CovariantTensor) (i : SpatialIndex) :
    ⟪spatialDirection i, matrixCLM S (spatialDirection i)⟫ = S i i := by
  rw [matrixCLM,Matrix.inner_toEuclideanCLM]
  simp only [spatialDirection,PiLp.ofLp_single,
    single_dotProduct,one_mul,Matrix.mulVec_single_one,Matrix.col_apply]

theorem drift_bound (g S : TensorField) {z : SpatialPoint}
    (hd : DifferentiableAt ℝ g z) (hi : ‖(g z)⁻¹‖ ≤ 2) (hg : ‖fderiv ℝ g z‖ ≤ 1)
    (hs : ∀ i k, |S z i k| ≤ 2) (j : SpatialIndex) :
    |⟪spatialDirection j,connectionDrift g S z⟫| ≤ 162 := by
  have h : ⟪spatialDirection j,connectionDrift g S z⟫ = connectionDrift g S z j := by
    rw [real_inner_comm]
    simpa only [spatialDirection,EuclideanSpace.basisFun_apply] using
      EuclideanSpace.inner_basisFun_real SpatialIndex (connectionDrift g S z) j
  rw [h]
  have hΓ (i k : SpatialIndex) : |coordinateChristoffel g z j i k| ≤ 9 := by
    refine (norm_coordinateChristoffel_le hd j i k).trans ?_
    calc
      _ ≤ 9/2 * 2 * (1:ℝ) := by gcongr
      _ = _ := by norm_num
  have ht (i k : SpatialIndex) : |S z i k * coordinateChristoffel g z j i k| ≤ 18 := by
    rw [abs_mul]
    calc
      _ ≤ (2:ℝ) * 9 := by gcongr; exact hs i k; exact hΓ i k
      _ = _ := by norm_num
  change |∑ i, ∑ k, S z i k * coordinateChristoffel g z j i k| ≤ 162
  calc
    _ ≤ ∑ _i : SpatialIndex, ∑ _k : SpatialIndex, (18:ℝ) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun k _ => ht i k)
    _ = _ := by norm_num [SpatialIndex]

end JSPPenrose.FixedProfileJet.EndBarrier
