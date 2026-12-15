module
public import DirichletFaceDecay

/-! A boundary Taylor estimate at every distance and a Lipschitz entry bracket. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FlatDirichlet
open Filter MeasureTheory Metric Set CompactFlatHessian
open scoped ContDiff Topology RealInnerProductSpace

theorem constant_dirichlet_normal_taylor {d : ℝ} (hd : 0≤d) (hd1 : d<1) :
    ∃ α > (0:ℝ), ∃ C > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ (A : TensorField) (f : SpatialPoint → ℝ) (r m M : ℝ),
      0<r → m<M → HalfBallCordesData A f r d →
      (∀ x∈upperClosedBall r, m*x 0 ≤ f x ∧ f x ≤ M*x 0) →
      (∀ x∈upperBall r, r*|principalValue A f x|≤(M-m)*ε) →
      ∃ slope ∈ Icc m M, ∀ x∈upperClosedBall r,
        |f x-slope*x 0| ≤ C*(M-m)*(‖x‖/r)^α*x 0 := by
  obtain ⟨ρ,hρ,hρ1,ε,hε,q,hq,hq1,decay⟩ := all_scale_boundary_affine_decay hd hd1
  have hρlt : ρ<1 := hρ1.trans_lt (by norm_num)
  let α := Real.log q / Real.log ρ
  have ha : 0<α := div_pos_of_neg_of_neg (Real.log_neg hq hq1) (Real.log_neg hρ hρlt)
  have hid : ρ^α=q := by
    rw [Real.rpow_def_of_pos hρ]
    dsimp only [α]
    rw [mul_div_cancel₀ _ (Real.log_neg hρ hρlt).ne,Real.exp_log hq]
  refine ⟨α,ha,q⁻¹,inv_pos.mpr hq,ε,hε,?_⟩
  intro A f r m M hr hw hdata hbr hs
  obtain ⟨s,hsi,hn⟩ := decay A f r m M hr hw hdata hbr hs
  refine ⟨s,hsi,fun x hx => ?_⟩
  have hx0 : 0≤x 0 := hx.2
  by_cases h : x=0
  · subst x
    obtain ⟨l,u⟩ := hbr 0 hx
    have hf0 : f 0=0 := le_antisymm (by simpa using u) (by simpa using l)
    simp [hf0]
  have ht : 0<‖x‖/r := div_pos (norm_pos_iff.mpr h) hr
  have ht1 : ‖x‖/r≤1 := (div_le_one hr).mpr (by simpa using hx.1)
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one ht ht1 hρ hρlt
  have hx' : x ∈ upperClosedBall (r*ρ^n) := ⟨mem_closedBall.mpr (by
    rw [dist_zero_right]
    simpa [mul_comm] using (div_le_iff₀ hr).mp hhi),hx0⟩
  have hpow (k : ℕ) : (ρ^k : ℝ)^α=q^k := by
    rw [← Real.rpow_natCast_mul hρ.le, mul_comm, Real.rpow_mul hρ.le,hid,Real.rpow_natCast]
  have hqstep := Real.rpow_le_rpow (pow_nonneg hρ.le _) hlo.le ha.le
  rw [hpow,pow_succ] at hqstep
  have hfactor : q^n ≤ q⁻¹*(‖x‖/r)^α := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hq).2 hqstep
  have hfin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfactor
    (sub_nonneg.mpr hw.le)) hx0
  exact (hn n x hx').trans (by linarith only [hfin])

theorem bracket_of_constant_dirichlet_gradient (f : SpatialPoint → ℝ) (r datum G : ℝ)
    (hf : ∀ x∈upperClosedBall r, DifferentiableAt ℝ f x)
    (hgrad : ∀ x∈upperClosedBall r, ‖gradient f x‖≤G)
    (hface : ∀ x∈upperClosedBall r, x 0=0 → f x=datum) :
    ∀ x∈upperClosedBall r, -G*x 0≤ f x-datum ∧ f x-datum≤G*x 0 := by
  intro x hx
  let n := spatialDirection (0:SpatialIndex)
  let p := x-x 0 • n
  have hn : ‖n‖=1 := by simp [n,spatialDirection]
  have hn0 : n 0=1 := by simp [n,spatialDirection]
  have hx0 : 0≤x 0 := hx.2
  have hp0 : p 0=0 := by change x 0-x 0*n 0=0; rw [hn0]; ring
  have hpN : ‖p‖≤‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i=0
    · subst i
      rw [hp0]
      simpa using sq_nonneg (x 0)
    · have hni : n i=0 := by simp [n,spatialDirection,hi]
      change (x i-x 0*n i)^2≤(x i)^2
      rw [hni,mul_zero,sub_zero]
  have hp : p∈upperClosedBall r := ⟨mem_closedBall.mpr (by
    rw [dist_zero_right]
    exact hpN.trans (by simpa using hx.1)),by change 0≤p 0; rw [hp0]⟩
  let c : SpatialPoint →L[ℝ] ℝ := PiLp.proj (𝕜:=ℝ) 2 (fun _ : SpatialIndex => ℝ) 0
  have hconv : Convex ℝ (upperClosedBall r) :=
    (convex_closedBall (0:SpatialPoint) r).inter (convex_halfSpace_ge c.isLinear 0)
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le hf
    (fun y hy => by simpa only [gradient,LinearIsometryEquiv.norm_map] using hgrad y hy) hp hx
  have hdist : ‖x-p‖=x 0 := by
    rw [show x-p=x 0 • n by dsimp only [p]; abel,norm_smul,hn,mul_one,Real.norm_of_nonneg hx0]
  rw [hdist,hface p hp hp0,Real.norm_eq_abs] at h
  obtain ⟨l,u⟩ := abs_le.mp h
  exact ⟨by linarith,u⟩

end JSPPenrose.FlatDirichlet
#print axioms JSPPenrose.FlatDirichlet.constant_dirichlet_normal_taylor
#print axioms JSPPenrose.FlatDirichlet.bracket_of_constant_dirichlet_gradient
