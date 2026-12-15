import JSPPenrose.EndTraceCoefficients

/-! An exact homogeneous trace solution has a positive zeroth-order coefficient with a common lower bound, including near a zero Dirichlet face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise


open CoupledWarp

theorem homogeneous_at (g : TensorField) (n τ : ℝ) (hn : 0 < n) (hτ : 0 < τ)
    (f : SpatialPoint → ℝ) (j : SpatialPoint → Input) {z : SpatialPoint}
    (hd : DifferentiableAt ℝ g z) (hp : (g z).PosDef)
    (hi : ‖(g z)⁻¹‖ ≤ 2) (hg : ‖fderiv ℝ g z‖ ≤ 1) (hf : ContDiffAt ℝ 2 f z)
    (hh : (j z).2.2.2 = coordinateHessian g f z)
    (eq : traceValue (g z)⁻¹ 0 n hn (j z) = τ * f z) :
    let S := fun y => tracePrincipal (g y)⁻¹ n hn (j y)
    let A := fun y => matrixCLM (S y)
    let b := connectionDrift g S
    let c := fun y => τ / fluxWeight (g y)⁻¹ n hn (j y)
    GoodAt A c z ∧ Coefficients A b c 162 (τ/Real.exp 1) z ∧
    ContDiffAt ℝ 2 f z ∧ nondivOperator A b c f z = 0 := by
  intro S A b c
  have hpos : (S z).PosDef := tracePrincipal_posDef _ hp.inv n hn (j z)
  obtain ⟨hw,hw'⟩ := flux_range (g z)⁻¹ n hn (j z)
  have hs := entry_bound _ hp.inv hi n hn (j z)
  refine ⟨⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hpos.isHermitian,?_,
    div_pos hτ hw⟩,⟨div_le_div_of_nonneg_left hτ.le hw hw',?_⟩,hf,?_⟩
  · intro ξ
    change 0 ≤ ⟪matrixCLM (S z) ξ,ξ⟫
    rw [real_inner_comm,matrixCLM,Matrix.inner_toEuclideanCLM]
    exact hpos.posSemidef.dotProduct_mulVec_nonneg _
  · intro i
    refine ⟨?_,drift_bound g S hd hi hg hs i⟩
    dsimp only [A]
    rw [diag_value]
    exact (le_abs_self _).trans ((hs i i).trans (by norm_num))
  dsimp only [A,b,c]
  rw [end_operator_eq_contraction g S _ f z hf]
  rw [traceValue_zeroTensor_contraction,hh] at eq
  dsimp only [S]
  field_simp [hw.ne']
  linarith only [eq]

theorem uniform_decay (g : TensorField) (n τ M : ℝ) (hn : 0 < n) (hτ : 0 < τ)
    (hM : 0 ≤ M) :
    ∃ d > (0:ℝ), ∀ (f : SpatialPoint → ℝ) (j : SpatialPoint → Input) (x : SpatialPoint),
      0 < ‖x‖ → ContinuousOn f (closedBall x (‖x‖/2)) →
      (∀ y ∈ closedBall x (‖x‖/2), |f y| ≤ M) →
      (∀ z ∈ ball x (‖x‖/2), f z ≠ 0 →
        DifferentiableAt ℝ g z ∧ (g z).PosDef ∧ ‖(g z)⁻¹‖ ≤ 2 ∧ ‖fderiv ℝ g z‖ ≤ 1 ∧
        ContDiffAt ℝ 2 f z ∧ (j z).2.2.2 = coordinateHessian g f z ∧
        traceValue (g z)⁻¹ 0 n hn (j z) = τ * f z) →
      |f x| ≤ 6*M*Real.exp (-(d*‖x‖)) := by
  obtain ⟨a,ha,small⟩ := choose_exponent (by norm_num : (0:ℝ)<162) (div_pos hτ (Real.exp_pos 1))
  refine ⟨a/6,by positivity,?_⟩
  intro f j x hx hcont hbd solve
  let S := fun y => tracePrincipal (g y)⁻¹ n hn (j y)
  rw [show a/6*‖x‖=a*(‖x‖/2/3) by ring]
  refine center_bound (fun y => matrixCLM (S y)) (connectionDrift g S)
    (fun y => τ / fluxWeight (g y)⁻¹ n hn (j y)) (half_pos hx) ha hM small hcont ?_
      (fun _ hz => hbd _ (sphere_subset_closedBall hz))
  intro z hz nz
  obtain ⟨hd,hp,hi,hg,hf,hh,eq⟩ := solve z hz nz
  exact homogeneous_at g n τ hn hτ f j hd hp hi hg hf hh eq

end JSPPenrose.FixedProfileJet.EndBarrier
