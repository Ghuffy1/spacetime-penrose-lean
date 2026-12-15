import JSPPenrose.DirectionalBarrier

/-! Exponential decay at the center of a ball from six plane barriers. No ellipticity constant or derivative estimate is assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace JSPPenrose.FixedProfileJet.EndBarrier
open Set Filter Metric Elliptic
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable (A : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint) (b : SpatialPoint → SpatialPoint)
  (c : SpatialPoint → ℝ)

theorem center_bound {f : SpatialPoint → ℝ} {x : SpatialPoint} {r a B μ M : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hm : 0 ≤ M) (small : (a^2+a)*B ≤ μ)
    (hc : ContinuousOn f (closedBall x r))
    (he : ∀ z ∈ ball x r, f z ≠ 0 → GoodAt A c z ∧ Coefficients A b c B μ z ∧
      ContDiffAt ℝ 2 f z ∧ nondivOperator A b c f z = 0)
    (hbd : ∀ z ∈ sphere x r, |f z| ≤ M) :
    |f x| ≤ 6*M*Real.exp (-(a*(r/3))) := by
  let k := M * Real.exp (-(a * (r/3)))
  let v := fun y => k * cap a x y
  have hk : 0 ≤ k := mul_nonneg hm (Real.exp_pos _).le
  have smooth : ContDiff ℝ 2 v := contDiff_const.mul (cap_smooth a x)
  have vp (z : SpatialPoint) : 0 ≤ v z :=
    mul_nonneg hk ((Real.exp_pos _).le.trans (cap_large ha x z))
  have super (z : SpatialPoint) (hz : z ∈ ball x r) (hn : f z ≠ 0) : Upper A b c v z :=
    upper_mul A b c hk (cap_upper A b c x z ha.le small (he z hz hn).2.1)
  have dom (z : SpatialPoint) (hz : z ∈ sphere x r) : |f z| ≤ v z := by
    have h := cap_large ha x z
    rw [mem_sphere.mp hz] at h
    calc
      _ ≤ M := hbd z hz
      _ = k * Real.exp (a*(r/3)) := by
        unfold k
        rw [mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
      _ ≤ v z := mul_le_mul_of_nonneg_left h hk
  have ctr : x ∈ closedBall x r := mem_closedBall_self hr.le
  have up : f x ≤ v x := by
    refine le_on_ball A b c hc smooth.continuous.continuousOn ?_
      (fun z hz => (le_abs_self _).trans (dom z hz)) x ctr
    intro z hz h
    have hn : f z ≠ 0 := (lt_of_le_of_lt (vp z) h).ne'
    obtain ⟨pos,_,reg,eq⟩ := he z hz hn
    exact ⟨pos,reg,smooth.contDiffAt,eq.trans_le (super z hz hn).2⟩
  have lo : -f x ≤ v x := by
    refine le_on_ball A b c (f:=fun z => -f z) hc.neg smooth.continuous.continuousOn ?_
      (fun z hz => (neg_le_abs _).trans (dom z hz)) x ctr
    intro z hz h
    have hn : f z ≠ 0 := (neg_pos.mp (lt_of_le_of_lt (vp z) h)).ne
    obtain ⟨pos,_,reg,eq⟩ := he z hz hn
    refine ⟨pos,reg.neg,smooth.contDiffAt,?_⟩
    rw [nondivOperator_neg A b c reg,eq,neg_zero]
    exact (super z hz hn).2
  have h := abs_le.mpr (show -v x ≤ f x ∧ f x ≤ v x from ⟨neg_le.mp lo,up⟩)
  apply h.trans
  dsimp only [v,k]
  rw [cap_center]
  exact le_of_eq (by ring)

theorem choose_exponent {B μ : ℝ} (hB : 0 < B) (hμ : 0 < μ) :
    ∃ a : ℝ, 0 < a ∧ (a^2+a)*B ≤ μ := by
  let a := min 1 (μ/(2*B))
  have ha : 0 < a := lt_min one_pos (by positivity)
  have h1 : a ≤ 1 := min_le_left _ _
  have h2 := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
    (show a ≤ μ/(2*B) from min_le_right _ _)
  exact ⟨a,ha,by nlinarith only [h2,mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr h1)) hB.le]⟩

end JSPPenrose.FixedProfileJet.EndBarrier
