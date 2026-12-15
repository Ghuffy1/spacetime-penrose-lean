module
public import OriginalWeakGradientHolder
public import JSPPenrose.HolderTaylorApproximation

/-! A radius and a tolerance uniform in the weak comparison and the normalized profile. -/

@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxis
open Filter MeasureTheory Metric Set
open scoped Topology ContDiff RealInnerProductSpace

theorem exists_affine_gain_scales {outer α C c : ℝ}
    (ho : 0 < outer) (ha : 0 < α) (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ β > (0:ℝ), β < 1 ∧ ∃ ρ > (0:ℝ), ρ < 1/16 ∧ ρ < outer ∧ ∃ ε > (0:ℝ), ε ≤ 1 ∧
      c*ε + C*ρ^(1+α) ≤ ρ^(1+β) := by
  let β := min (α/2) (1/2)
  have hb : 0 < β := lt_min (by positivity) (by norm_num)
  have hb1 : β < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdiff : 0 < α - β := by have := min_le_left (α/2) (1/2 : ℝ); dsimp [β]; linarith
  let t := 1 / (2*(C+1))
  have ht : 0 < t := by dsimp [t]; positivity
  let ρ := min (min (outer/2) (1/32)) (t ^ (α-β)⁻¹)
  have hp : 0 < ρ := lt_min (lt_min (by positivity) (by norm_num)) (Real.rpow_pos_of_pos ht _)
  have hpOuter : ρ < outer := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hp16 : ρ < 1/16 := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hpSmall : ρ^(α-β) ≤ t := by
    have h := Real.rpow_le_rpow hp.le (min_le_right (min (outer/2) (1/32)) (t ^ (α-β)⁻¹)) hdiff.le
    simpa only [Real.rpow_inv_rpow ht.le hdiff.ne'] using h
  have hCt : C*t ≤ 1/2 := by
    dsimp only [t]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < 2*(C+1))]
    linarith
  have hCpow : C*ρ^(α-β) ≤ 1/2 := (mul_le_mul_of_nonneg_left hpSmall hC).trans hCt
  let T := ρ^(1+β)
  have hT : 0 < T := Real.rpow_pos_of_pos hp _
  let ε := min 1 (T/(2*(c+1)))
  have he : 0 < ε := lt_min zero_lt_one (by positivity)
  have hcε : c*ε ≤ T/2 := by
    have hupper := (le_div_iff₀ (by positivity : 0 < 2*(c+1))).mp (min_le_right 1 (T/(2*(c+1))))
    dsimp only [ε] at he ⊢
    nlinarith only [he,hupper]
  have hCρ : C*ρ^(1+α) ≤ T/2 := by
    rw [show 1+α = (α-β)+(1+β) by ring, Real.rpow_add hp, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hCpow hT.le).trans_eq (by dsimp only [T]; ring)
  exact ⟨β,hb,hb1,ρ,hp,hp16,hpOuter,ε,he,min_le_left _ _,by linarith⟩

theorem uniform_affine_approximation_of_close_holder_remainder
    {outer α C c β ρ ε : ℝ}
    (ha : 0 < α) (hC : 0 ≤ C) (hb : 0 < β) (hp : 0 < ρ) (hp1 : ρ ≤ 1)
    (hpOuter : ρ < outer) (hbudget : c*ε + C*ρ^(1+α) ≤ ρ^(1+β))
    {q w : SpatialPoint → ℝ} (hq : ContDiffOn ℝ 1 q (ball 0 outer))
    (hh : HolderOnWith (Real.toNNReal C) (Real.toNNReal α) (gradient q) (ball 0 outer))
    (hclose : ∀ x, |q x - w x| ≤ c*ε)
    (hval : ∀ x ∈ closedBall (0:SpatialPoint) ρ, |w x| ≤ 1) :
    ∃ (m : SpatialPoint →L[ℝ] ℝ) (b : ℝ), ‖m‖ ≤ 4/ρ ∧ |b| ≤ 2 ∧
      ∀ x ∈ closedBall (0:SpatialPoint) ρ, |w x - (m x + b)| ≤ ρ^(1+β) := by
  let m := fderiv ℝ q 0
  let b := q 0
  have hc0 : (0:SpatialPoint) ∈ ball 0 outer := mem_ball_self (hp.trans hpOuter)
  have hdiff (x : SpatialPoint) (hx : x ∈ ball 0 outer) : DifferentiableAt ℝ q x :=
    ((hq x hx).contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hholder (x : SpatialPoint) (hx : x ∈ ball 0 outer) :
      ‖gradient q x-gradient q 0‖ ≤ C * dist x 0 ^ α := by
    simpa only [dist_eq_norm, Real.coe_toNNReal C hC, Real.coe_toNNReal α ha.le] using hh.dist_le hx hc0
  have herror (x : SpatialPoint) (hx : x ∈ closedBall 0 ρ) : |w x - (m x+b)| ≤ ρ^(1+β) := by
    have htaylor := affine_taylor_error_power_bound q 0 ρ outer C α hp hpOuter hC ha.le hdiff hholder x hx
    simp only [sub_zero] at htaylor
    calc
      _ = |(w x-q x) + (q x-q 0-m x)| := by congr 1; dsimp [b]; ring
      _ ≤ |w x-q x| + |q x-q 0-m x| := abs_add_le _ _
      _ ≤ c*ε + C*ρ^(1+α) := add_le_add (by rw [abs_sub_comm]; exact hclose x) htaylor
      _ ≤ _ := hbudget
  have hpow : ρ^(1+β) ≤ 1 := Real.rpow_le_one hp.le hp1 (by linarith)
  have haff (x : SpatialPoint) (hx : x ∈ closedBall 0 ρ) : |m x + b| ≤ 2 := by
    have h := (herror x hx).trans hpow
    exact (show |m x+b| ≤ |w x| + |w x-(m x+b)| by
      simpa only [Real.norm_eq_abs,sub_sub_cancel] using norm_sub_le (w x) (w x-(m x+b))).trans (by linarith [hval x hx])
  have hbnd : |b| ≤ 2 := by simpa only [map_zero,zero_add] using haff 0 (mem_closedBall_self hp.le)
  have hlinear : ‖m‖ ≤ 4/ρ := by
    apply m.opNorm_le_bound (by positivity)
    intro x
    by_cases hx : x=0
    · simp [hx]
    let t := ρ/‖x‖
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have ht : 0 < t := div_pos hp hn
    have hball : t • x ∈ closedBall (0:SpatialPoint) ρ := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg ht.le]
      exact (div_mul_cancel₀ _ hn.ne').le
    have hlin : |m (t • x)| ≤ 4 := by
      calc
        _ = |(m (t • x)+b)-b| := by rw [add_sub_cancel_right]
        _ ≤ |m (t • x)+b| + |b| := by simpa only [Real.norm_eq_abs] using norm_sub_le (m (t • x)+b) b
        _ ≤ _ := by linarith [haff _ hball]
    rw [map_smul,smul_eq_mul,abs_mul,abs_of_nonneg ht.le] at hlin
    change |m x| ≤ _
    calc
      _ ≤ 4/t := (le_div_iff₀ ht).2 (by simpa only [mul_comm] using hlin)
      _ = _ := by dsimp only [t]; field_simp [hp.ne',hn.ne']
  exact ⟨m,b,hlinear,hbnd,herror⟩

end JSPPenrose.FixedAxis
#print axioms JSPPenrose.FixedAxis.exists_affine_gain_scales
#print axioms JSPPenrose.FixedAxis.uniform_affine_approximation_of_close_holder_remainder
