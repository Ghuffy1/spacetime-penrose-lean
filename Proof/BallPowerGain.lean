import BallSobolevStep

/-! The 11/10 power gain on smaller balls from the actual Caccioppoli
energy and the squared-weight term in (15). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace JSPPenrose.FixedProfileJet
open Filter MeasureTheory Metric Set ClosedFloorEstimates
open scoped Topology ContDiff NNReal

private theorem cutoff_function (x : SpatialPoint) {u v : ℝ} (hu : 0≤u) (gap : u<v) {c : ℝ}
    (deriv : ∀ {a b : ℝ}, 0≤a → a<b → ∀ y : SpatialPoint, ‖_root_.gradient (DeGiorgi.ballCutoff x a b) y‖≤c/(b-a)) :
    let w := (u+v)/2
    let η := DeGiorgi.ballCutoff x u w
    ContDiff ℝ 1 η ∧ tsupport η⊆closedBall x w ∧ HasCompactSupport η ∧
      (∀ y, η y∈Icc (0:ℝ) 1 ∧ ‖fderiv ℝ η y‖≤2*c*(v-u)⁻¹) ∧ ∀ y∈ball x u, η y=1 := by
  intro w η
  have uw : u<w := by dsimp [w]; linarith
  have inc := DeGiorgi.ballCutoff_support x hu uw
  refine ⟨(DeGiorgi.ballCutoff_smooth x u w).of_le (by simp),inc,
    (isCompact_closedBall x w).of_isClosed_subset (isClosed_tsupport _) inc,?_,?_⟩
  · intro y
    refine ⟨DeGiorgi.ballCutoff_bounds x u w y,?_⟩
    have id : ‖_root_.gradient η y‖=‖fderiv ℝ η y‖ := (InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map _
    rw [←id]
    apply (deriv hu uw y).trans_eq
    rw [show w-u=(v-u)/2 by dsimp [w]; ring,←div_eq_mul_inv]
    field_simp [ne_of_gt (sub_pos.mpr gap)]
  · intro y hy
    exact DeGiorgi.ballCutoff_eq_one x hu uw (ball_subset_closedBall hy)

set_option maxHeartbeats 700000 in
/-- The input bounds are the squared weight on the outer closed ball and
the power energy for compact cutoffs. The gain constant is chosen before
the ball, solution, weight, radii and exponent. -/
theorem ball_sobolev_power_gain (A mass : ℝ) (hA : 0≤A) (hm : 0≤mass) :
    ∃ C>(0:ℝ), ∀ (x : SpatialPoint) (u v k : ℝ), 0≤u → u<v → 1≤k →
      ∀ (U : Set SpatialPoint), IsOpen U → closedBall x v⊆U → ∀ (z X : SpatialPoint → ℝ),
      ContDiffOn ℝ 1 z U → Continuous X → (∀ y, 0<X y) → (∀ y∈closedBall x v, 1≤X y) →
      (∫ y in closedBall x v, (X y)^2)≤mass →
      (∀ η : SpatialPoint → ℝ, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η⊆ball x v →
        IntegrableOn (ballPowerEnergy k z X η) (ball x v) ∧ IntegrableOn (ballPowerError k z X η) (ball x v) ∧
        (∫ y in ball x v, ballPowerEnergy k z X η y)≤A*(∫ y in ball x v, ballPowerError k z X η y)) →
      (∫ y in ball x u, X y*Real.exp ((11/5:ℝ)*k*z y))^(10/11:ℝ) ≤
        C*k^2*(1+((v-u)⁻¹)^2)*(∫ y in ball x v, X y*Real.exp (2*k*z y)) := by
  let S := ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure SpatialPoint) (4/3) : ℝ≥0) : ℝ)^2*mass^(1/2:ℝ)
  have hS : 0≤S := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hm _)
  obtain ⟨c,hc,cut⟩ := DeGiorgi.exists_ballCutoff_gradient_bound
  let B := 2*S+2*S*A+A
  let D := 4*c^2+1
  have hB : 0≤B := by dsimp [B]; positivity
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨max 1 (B*D),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x u v k hu gap hk U ho inside z X hz hX xpos lower massBound energy
  let w := (u+v)/2
  let K := closedBall x w
  let V := ball x v
  let η := DeGiorgi.ballCutoff x u w
  let ψ := fun y => η y*Real.exp (k*z y)
  let L := ballPowerEnergy k z X η
  let R := ballPowerError k z X η
  let e := fun y => X y*Real.exp (2*k*z y)
  let deriv := fun y => ‖fderiv ℝ ψ y‖^2/X y
  let value := fun y => (X y*|ψ y|)^2
  have uw : u<w := by dsimp [w]; linarith
  have wv : w<v := by dsimp [w]; linarith
  have kv : K⊆V := closedBall_subset_ball wv
  have vc : V⊆closedBall x v := ball_subset_closedBall
  have compactK : IsCompact K := isCompact_closedBall _ _
  have ku : K⊆U := kv.trans (vc.trans inside)
  obtain ⟨regular,supp,comp,cutBounds,one⟩ := cutoff_function x hu gap (c:=c) (fun h h' y => cut x h h' y)
  have hη : ContDiff ℝ 1 η := regular
  have htest := exponential_cutoff_regular ho z η k hz hη (supp.trans ku)
  obtain ⟨iL,iR,est⟩ := energy η hη comp (supp.trans kv)
  have lpos (y) : 0≤L y := by
    have xx := xpos y
    dsimp [L,ballPowerEnergy]
    positivity
  have rpos (y) : 0≤R y := by
    have xx := xpos y
    dsimp [R,ballPowerError]
    positivity
  have ep (y) : 0≤e y := mul_nonneg (xpos y).le (Real.exp_pos _).le
  have ei : IntegrableOn e V := (((hX.continuousOn.mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hz.continuousOn))).mono inside).integrableOn_compact
      (isCompact_closedBall x v)).mono_set vc
  have en : 0≤∫ y in V, e y := integral_nonneg ep
  have rn : 0≤∫ y in V, R y := integral_nonneg rpos
  have wi : IntegrableOn deriv K := ((htest.2.continuous_fderiv (by simp)).norm.pow 2).continuousOn.div
    hX.continuousOn (fun y _ => (xpos y).ne') |>.integrableOn_compact compactK
  have vi : IntegrableOn value K := ((hX.mul htest.2.continuous.abs).pow 2).continuousOn.integrableOn_compact compactK
  have lK := setIntegral_mono_set iL (Filter.Eventually.of_forall lpos) (Filter.Eventually.of_forall kv)
  have rK := setIntegral_mono_set iR (Filter.Eventually.of_forall rpos) (Filter.Eventually.of_forall kv)
  have both (y) (hy : y∈K) : deriv y≤2*R y+2*k*L y ∧ value y≤L y :=
    cutoff_gradient_and_value z X η k y ((hz.contDiffAt (ho.mem_nhds (ku hy))).differentiableAt one_ne_zero)
      (hη.differentiable one_ne_zero y) (lower y (vc (kv hy))) hk
  have jd := integral_mono_ae wi (((iR.mono_set kv).const_mul 2).add ((iL.mono_set kv).const_mul (2*k)))
    ((ae_restrict_mem compactK.measurableSet).mono fun y hy => (both y hy).1)
  change (∫ y in K, deriv y)≤∫ y in K, 2*R y+2*k*L y at jd
  rw [integral_add ((iR.mono_set kv).const_mul 2) ((iL.mono_set kv).const_mul (2*k)),integral_const_mul,integral_const_mul] at jd
  have jv := (integral_mono_ae vi (iL.mono_set kv) ((ae_restrict_mem compactK.measurableSet).mono
    fun y hy => (both y hy).2)).trans lK
  have ks := (kv.trans vc)
  have mx := (setIntegral_mono_set (((hX.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x v)) :
    IntegrableOn (fun y => (X y)^2) (closedBall x v)) (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (Filter.Eventually.of_forall ks)).trans massBound
  have mpos : 0≤∫ y in K, (X y)^2 := integral_nonneg fun y => sq_nonneg _
  have factor := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow mpos mx (by norm_num : (0:ℝ)≤1/2))
    (sq_nonneg ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure SpatialPoint) (4/3) : ℝ≥0):ℝ))
  have wn : 0≤∫ y in K, deriv y := integral_nonneg fun y => div_nonneg (sq_nonneg _) (xpos y).le
  have sob := weighted_chart_sobolev K compactK ψ X htest.2 (htest.1.trans supp) hX xpos
  have up : (∫ y in K, X y*|ψ y|^(11/5:ℝ))^(10/11:ℝ) ≤ B*k*(∫ y in V, R y) := by
    apply sob.trans
    change _*(∫ y in K, deriv y)+(∫ y in K, value y)≤_
    have derBound : (∫ y in K, deriv y) ≤ (2+2*k*A)*(∫ y in V, R y) := by
      change (∫ y in V, L y)≤A*(∫ y in V, R y) at est
      linarith only [jd,rK,mul_le_mul_of_nonneg_left (lK.trans est) (by positivity : 0≤2*k)]
    have coeff : S*(2+2*k*A)+A≤B*k := by
      dsimp only [B]
      linarith only [mul_le_mul_of_nonneg_right hk (show 0≤2*S+A by positivity)]
    change _ ≤ S at factor
    linarith only [mul_le_mul_of_nonneg_right factor wn,mul_le_mul_of_nonneg_left derBound hS,
      jv.trans est,mul_le_mul_of_nonneg_right coeff rn]
  have integrand : IntegrableOn (fun y => X y*|ψ y|^(11/5:ℝ)) K :=
    (hX.mul (htest.2.continuous.abs.rpow_const (fun _ => Or.inr (by norm_num)))).continuousOn.integrableOn_compact compactK
  have uk : ball x u⊆K := (ball_subset_ball uw.le).trans ball_subset_closedBall
  have id (y) (hy : y∈ball x u) : X y*Real.exp ((11/5:ℝ)*k*z y)=X y*|ψ y|^(11/5:ℝ) := by
    have oney : η y=1 := one y hy
    simp only [ψ,oney,one_mul,abs_of_pos (Real.exp_pos _),←Real.exp_mul]
    congr 2
    ring
  have low : (∫ y in ball x u, X y*Real.exp ((11/5:ℝ)*k*z y))≤∫ y in K, X y*|ψ y|^(11/5:ℝ) :=
    (setIntegral_congr_fun measurableSet_ball id).trans_le (setIntegral_mono_set integrand
      (Filter.Eventually.of_forall fun y => mul_nonneg (xpos y).le (Real.rpow_nonneg (abs_nonneg _) _)) (Filter.Eventually.of_forall uk))
  let h := (v-u)⁻¹
  have gapPos : 0≤h := (inv_pos.mpr (sub_pos.mpr gap)).le
  have err (y : SpatialPoint) : R y≤(D*k*(1+h^2))*e y := by
    obtain ⟨range,db⟩ := cutBounds y
    have d2 := pow_le_pow_left₀ (norm_nonneg _) db 2
    have η2 := pow_le_pow_left₀ range.1 range.2 2
    have val : ‖fderiv ℝ η y‖^2+k*(η y)^2 ≤ 4*c^2*h^2+k := by
      change ‖fderiv ℝ η y‖^2≤(2*c*h)^2 at d2
      linarith only [d2,mul_le_mul_of_nonneg_left η2 (zero_le_one.trans hk)]
    have bg : 4*c^2*h^2+k ≤ D*k*(1+h^2) := by
      dsimp only [D]
      linarith only [mul_le_mul_of_nonneg_right hk (show 0≤4*c^2*h^2 by positivity),
        show 0≤4*c^2*k by positivity,show 0≤k*h^2 by positivity]
    change Real.exp _*X y*_≤_*e y
    rw [show e y=Real.exp (2*k*z y)*X y from mul_comm _ _,mul_comm (D*k*(1+h^2))]
    exact mul_le_mul_of_nonneg_left (val.trans bg) (mul_nonneg (Real.exp_pos _).le (xpos y).le)
  have rhs := integral_mono_ae iR (ei.const_mul (D*k*(1+h^2))) (Filter.Eventually.of_forall err)
  change (∫ y in V, R y) ≤ ∫ y in V, (D*k*(1+h^2))*e y at rhs
  rw [integral_const_mul] at rhs
  have small : 0≤∫ y in ball x u, X y*Real.exp ((11/5:ℝ)*k*z y) := integral_nonneg fun y => mul_nonneg (xpos y).le (Real.exp_pos _).le
  apply (Real.rpow_le_rpow small low (by norm_num : (0:ℝ)≤10/11)).trans (up.trans ?_)
  have kpos := zero_le_one.trans hk
  linarith only [mul_le_mul_of_nonneg_left rhs (mul_nonneg hB kpos),mul_le_mul_of_nonneg_right
    (le_max_right 1 (B*D)) (show 0≤k^2*(1+h^2)*(∫ y in V, e y) by positivity)]

end JSPPenrose.FixedProfileJet
#print axioms JSPPenrose.FixedProfileJet.ball_sobolev_power_gain
