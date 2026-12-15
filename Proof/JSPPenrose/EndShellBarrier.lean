import JSPPenrose.EndQuadraticConvex

/-! The squared radius gives a linear distance-to-face bound from any bound at one unit inside the moving face. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (b : SpatialPoint → SpatialPoint)
  (c : SpatialPoint → ℝ)

def shell (R : ℝ) := {x : SpatialPoint | R-1 ≤ ‖x‖ ∧ ‖x‖ ≤ R}

def cover (R M : ℝ) (y : SpatialPoint) := 2*M/R * (R^2/2 - quadraticRadius y)

theorem shell_compact (R : ℝ) : IsCompact (shell R) := by
  have eq : shell R = closedBall (0:SpatialPoint) R ∩ {x | R-1 ≤ ‖x‖} := by
    ext x
    simp [shell,and_comm]
  rw [eq]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)

theorem cover_bounds {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    {y : SpatialPoint} (h : y ∈ shell R) :
    0 ≤ cover R M y ∧ cover R M y ≤ 2*M*(R-‖y‖) ∧ (‖y‖=R-1 → M ≤ cover R M y) := by
  have rp := zero_lt_one.trans_le hR
  have nonneg := sub_nonneg.mpr h.2
  have eq : cover R M y = M*(R-‖y‖)*(R+‖y‖)/R := by
    unfold cover quadraticRadius
    ring
  rw [eq]
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ rp).mpr
    nlinarith only [mul_nonneg (mul_nonneg hM nonneg) nonneg]
  intro hi
  rw [hi]
  apply (le_div_iff₀ rp).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hR hM]

theorem cover_upper {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) {z : SpatialPoint}
    (hz : z ∈ shell R) (hc : 0 < c z)
    (hq : nondivOperator A b c quadraticRadius z ≤ c z * quadraticRadius z) :
    Upper A b c (cover R M) z := by
  have reg : ContDiffAt ℝ 2 quadraticRadius z := quadraticRadius_contDiff.contDiffAt.of_le (by norm_num)
  have hu : ContDiffAt ℝ 2 (fun y => R^2/2 - quadraticRadius y) z := contDiffAt_const.sub reg
  have hh : 0 ≤ R^2/2 - quadraticRadius z := by
    unfold quadraticRadius
    nlinarith only [sq_le_sq' ((neg_nonpos.mpr (zero_le_one.trans hR)).trans (norm_nonneg z)) hz.2]
  apply upper_mul A b c (by positivity : 0 ≤ 2*M/R) (f:=fun y => R^2/2 - quadraticRadius y)
  refine ⟨hu,?_⟩
  rw [nondivOperator_sub A b c contDiffAt_const reg,nondivOperator_const]
  exact sub_nonneg.mpr (hq.trans (mul_le_mul_of_nonneg_left (sub_nonneg.mp hh) hc.le))

theorem shell_comparison {f : SpatialPoint → ℝ} {R M : ℝ}
    (hR : 1 ≤ R) (hM : 0 ≤ M) (hcont : ContinuousOn f (shell R))
    (hi : ∀ y ∈ shell R, ‖y‖=R-1 → f y ≤ M) (ho : ∀ y ∈ shell R, ‖y‖=R → f y = 0)
    (he : ∀ y ∈ shell R, R-1<‖y‖ → ‖y‖<R → f y ≠ 0 → GoodAt A c y ∧
      ContDiffAt ℝ 2 f y ∧ nondivOperator A b c f y = 0 ∧
      nondivOperator A b c quadraticRadius y ≤ c y * quadraticRadius y) :
    ∀ x ∈ shell R, f x ≤ 2*M*(R-‖x‖) := by
  intro x hx
  apply le_trans _ (cover_bounds hR hM hx).2.1
  by_contra! h
  have hv : Continuous (cover R M) :=
    continuous_const.mul (continuous_const.sub quadraticRadius_contDiff.continuous)
  obtain ⟨y,hy,hm⟩ := (shell_compact R).exists_isMaxOn ⟨x,hx⟩ (hcont.sub hv.continuousOn)
  have high : 0 < f y - cover R M y := (sub_pos.mpr h).trans_le (hm hx)
  obtain ⟨hpos,_,hin⟩ := cover_bounds hR hM hy
  have inner := hy.1.lt_of_ne fun eq => (sub_pos.mp high).not_ge ((hi y hy eq.symm).trans (hin eq.symm))
  have hf := hpos.trans_lt (sub_pos.mp high)
  have outer := hy.2.lt_of_ne fun eq => hf.ne' (ho y hy eq)
  obtain ⟨⟨symm,pos,cp⟩,reg,eq,hq⟩ := he y hy inner outer hf.ne'
  obtain ⟨smooth,op⟩ := cover_upper A b c hR hM hy cp hq
  have loc : IsLocalMax (fun z => f z - cover R M z) y := by
    apply hm.isLocalMax
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt inner,
      continuous_norm.continuousAt.eventually_lt_const outer] with z lo up
    exact ⟨lo.le,up.le⟩
  have hle := le_nondivOperator_of_isLocalMax (b:=b) (c:=c) symm pos (reg.sub smooth) loc
  rw [nondivOperator_sub A b c reg smooth,eq] at hle
  exact (mul_pos cp high).not_ge (hle.trans (sub_nonpos.mpr op))

end JSPPenrose.FixedProfileJet.EndBarrier
