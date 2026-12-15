import JSPPenrose.PositiveAbsComparison

/-! Exponential supersolutions using only upper bounds for diagonal entries and drift components. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (b : SpatialPoint → SpatialPoint)
  (c : SpatialPoint → ℝ)

def plane (a : ℝ) (x : SpatialPoint) (i : SpatialIndex) (y : SpatialPoint) :=
  Real.exp (a * (y i - x i))

theorem plane_eq (a : ℝ) (x : SpatialPoint) (i : SpatialIndex) :
    plane a x i = fun y => Real.exp (-(a*x i)) * expInner a (spatialDirection i) y := by
  funext y
  unfold plane expInner
  have h : ⟪spatialDirection i,y⟫ = y i := by
    rw [real_inner_comm]
    simpa only [spatialDirection,EuclideanSpace.basisFun_apply] using
      EuclideanSpace.inner_basisFun_real SpatialIndex y i
  rw [h,← Real.exp_add]
  congr 1
  ring

theorem plane_upper (x z : SpatialPoint) (i : SpatialIndex) {a : ℝ}
    (h : a^2 * ⟪spatialDirection i,A z (spatialDirection i)⟫ -
      a * ⟪spatialDirection i,b z⟫ ≤ c z) :
    Upper A b c (plane a x i) z := by
  rw [plane_eq]
  apply upper_mul A b c (Real.exp_pos _).le
  refine ⟨(contDiff_expInner a _).contDiffAt,?_⟩
  rw [nondivOperator_expInner]
  exact mul_nonneg (by linarith) (expInner_pos _ _ _).le

def cap (a : ℝ) (x y : SpatialPoint) :=
  ∑ i, (plane a x i y + plane (-a) x i y)

theorem cap_center (a : ℝ) (x : SpatialPoint) : cap a x x = 6 := by
  norm_num [cap,plane,SpatialIndex]

theorem cap_smooth (a : ℝ) (x : SpatialPoint) : ContDiff ℝ 2 (cap a x) := by
  have hs (r : ℝ) (i : SpatialIndex) : ContDiff ℝ 2 (plane r x i) := by
    rw [plane_eq]
    exact contDiff_const.mul (contDiff_expInner _ _)
  exact ContDiff.sum fun i _ => (hs a i).add (hs (-a) i)

def Coefficients (B μ : ℝ) (z : SpatialPoint) : Prop :=
  μ ≤ c z ∧ ∀ i, ⟪spatialDirection i,A z (spatialDirection i)⟫ ≤ B ∧
    |⟪spatialDirection i,b z⟫| ≤ B

theorem cap_upper (x z : SpatialPoint) {a B μ : ℝ} (ha : 0 ≤ a)
    (small : (a^2+a)*B ≤ μ) (bd : Coefficients A b c B μ z) :
    Upper A b c (cap a x) z := by
  apply upper_sum A b c Finset.univ (f:=fun i y => plane a x i y + plane (-a) x i y)
  intro i
  have h := (bd.2 i)
  have hi := mul_le_mul_of_nonneg_left h.1 (sq_nonneg a)
  obtain ⟨lo,up⟩ := abs_le.mp h.2
  apply upper_add
  · apply plane_upper
    linarith only [small,bd.1,hi,mul_le_mul_of_nonneg_left lo ha]
  · apply plane_upper
    linarith only [small,bd.1,hi,mul_le_mul_of_nonneg_left up ha]

theorem cap_large {a : ℝ} (ha : 0 < a) (x y : SpatialPoint) :
    Real.exp (a*(dist y x/3)) ≤ cap a x y := by
  have he : ∃ i : SpatialIndex, dist y x / 3 ≤ |y i - x i| := by
    by_contra! hall
    have hpos : 0 < dist y x / 3 := (abs_nonneg _).trans_lt (hall 0)
    have hs := Finset.sum_lt_sum_of_nonempty (s:=Finset.univ) Finset.univ_nonempty
      (fun i _ => (sq_lt_sq.mpr ((hall i).trans_eq (abs_of_pos hpos).symm)))
    have heq : (∑ i, (y i - x i)^2) = dist y x ^ 2 := by
      rw [dist_eq_norm,EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    rw [heq,Finset.sum_const,Finset.card_univ] at hs
    norm_num [SpatialIndex] at hs
    nlinarith [sq_nonneg (dist y x)]
  obtain ⟨i,hi⟩ := he
  have pos (r : ℝ) (k : SpatialIndex) : 0 ≤ plane r x k y := (Real.exp_pos _).le
  refine le_trans ?_ (Finset.single_le_sum (f:=fun k => plane a x k y + plane (-a) x k y)
    (fun k _ => add_nonneg (pos _ _) (pos _ _)) (Finset.mem_univ i))
  rcases le_or_gt 0 (y i - x i) with h|h
  · rw [abs_of_nonneg h] at hi
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi ha.le)).trans
      (le_add_of_nonneg_right (pos _ _))
  · rw [abs_of_neg h] at hi
    apply le_trans _ (le_add_of_nonneg_left (pos a i))
    apply Real.exp_le_exp.mpr
    rw [neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left hi ha.le

end JSPPenrose.FixedProfileJet.EndBarrier
