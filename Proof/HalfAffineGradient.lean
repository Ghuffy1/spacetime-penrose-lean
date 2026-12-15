module

public import GradientFromAffineDecay
import all GradientFromAffineDecay
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! Recover the derivative of the original solution from scale-wise affine estimates. -/
@[expose] public section
noncomputable section
namespace JSPPenrose.FixedAxisFreezing

open Filter Metric Set
open scoped Topology

def hasUpperAffineValueBounds (f : SpatialPoint → ℝ) (x : SpatialPoint) (R C α : ℝ) : Prop :=
  ∀ s, 0 < s → s ≤ R → ∃ p : SpatialPoint →L[ℝ] ℝ, ∃ b : ℝ,
    ∀ y ∈ closedBall x s, 0≤y 0 → |f y-(p y+b)| ≤ C*s^(1+α)

theorem secant_error_of_upper_affine_values (f : SpatialPoint → ℝ) (x v : SpatialPoint) {s R C α : ℝ}
    (hs : 0 < s) (hsR : s ≤ R) (hα : 0 < α) (hv : ‖v‖ ≤ 1) (hf : DifferentiableAt ℝ f x)
    (hx0 : 0≤x 0) (hv0 : 0≤v 0) (ha : hasUpperAffineValueBounds f x R C α) :
    |(f (x+s • v)-f x)/s-fderiv ℝ f x v| ≤ (6*C/(1-(1/2:ℝ)^α))*s^α := by
  let t := fun n : ℕ => s*(1/2:ℝ)^n
  let w := fun n : ℕ => secantInDirection f x v (t n)
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have hts (n : ℕ) : t n ≤ s := mul_le_of_le_one_right hs.le (pow_le_one₀ (by norm_num) (by norm_num))
  have htn (n : ℕ) : t (n+1) = t n/2 := by dsimp only [t]; rw [pow_succ]; ring
  have hcomm (n : ℕ) : ((1/2:ℝ)^n)^α = ((1/2:ℝ)^α)^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,Real.mul_rpow (by positivity) (by norm_num),ih,pow_succ]
  have habove (n : ℕ) : 0≤(x+t n • v) 0 := add_nonneg hx0 (mul_nonneg (ht n).le hv0)
  have hdiff (n : ℕ) : dist (w n) (w (n+1)) ≤ (6*C*s^α)*((1/2:ℝ)^α)^n := by
    obtain ⟨p,b,hp⟩ := ha _ (ht n) ((hts n).trans hsR)
    have hx := hp x (mem_closedBall_self (ht n).le) hx0
    have h₁ := secant_affine_error f x v (ht n) p b hx (hp _ (unit_step_mem x v (ht n).le hv) (habove n))
    have hh : t (n+1) ≤ t n := by rw [htn]; exact (half_lt_self (ht n)).le
    have h₂ := secant_affine_error f x v (ht (n+1)) p b hx
      (hp _ (closedBall_subset_closedBall hh (unit_step_mem x v (ht _).le hv)) (habove _))
    calc
      _ ≤ dist (w n) (p v) + dist (p v) (w (n+1)) := dist_triangle _ _ _
      _ ≤ 2*(C*(t n)^(1+α))/t n + 2*(C*(t n)^(1+α))/t (n+1) :=
        add_le_add (by simpa only [Real.dist_eq,w] using h₁)
          (by rw [dist_comm,Real.dist_eq]; exact h₂)
      _ = 6*C*(t n)^α := by rw [htn,Real.rpow_add (ht n),Real.rpow_one]; field_simp [(ht n).ne']; ring
      _ = _ := by dsimp only [t]; rw [Real.mul_rpow hs.le (by positivity),hcomm]; ring
  have hl : Tendsto t atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall (fun n => ht n)⟩
    simpa only [mul_zero] using (tendsto_const_nhds (x:=s)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num))
  have hw : Tendsto w atTop (𝓝 (fderiv ℝ f x v)) := by
    simpa only [w,secantInDirection,Function.comp_def,div_eq_inv_mul,smul_eq_mul] using
      ((hf.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.comp hl)
  have h := dist_le_of_le_geometric_of_tendsto₀ _ _ (Real.rpow_lt_one (by norm_num) (by norm_num) hα) hdiff hw
  rw [Real.dist_eq] at h
  simpa only [w,t,pow_zero,mul_one,secantInDirection] using h.trans_eq (show
    6*C*s^α/(1-(1/2:ℝ)^α) = 6*C/(1-(1/2:ℝ)^α)*s^α by ring)

/-- A common family of affine value bounds at two nearby centers gives a
Hölder estimate for their actual coordinate derivatives, with a constant
independent of the solution. -/
theorem derivative_holder_of_upper_affine_values (f : SpatialPoint → ℝ) (x y : SpatialPoint) {R C α : ℝ}
    (hC : 0 ≤ C) (hα : 0 < α) (hxy : 2*dist x y ≤ R)
    (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y)
    (hx0 : 0≤x 0) (hy0 : 0≤y 0) (hax : hasUpperAffineValueBounds f x R C α) (hay : hasUpperAffineValueBounds f y R C α) :
    ‖fderiv ℝ f x-fderiv ℝ f y‖ ≤
      (2*(6*C/(1-(1/2:ℝ)^α))+4*C*(2:ℝ)^(1+α))*(dist x y)^α := by
  by_cases heq : x=y
  · simp [heq,Real.zero_rpow hα.ne']
  let d := dist x y
  have hd : 0 < d := dist_pos.mpr heq
  have hdR : d ≤ R := by change 2*d ≤ R at hxy; linarith
  let A := 6*C/(1-(1/2:ℝ)^α)
  have hden : 0 < 1-(1/2:ℝ)^α := sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hα)
  have hAnon : 0 ≤ A := div_nonneg (by positivity) hden.le
  change ‖_‖ ≤ (2*A+4*C*(2:ℝ)^(1+α))*d^α
  have forward (v : SpatialPoint) (hv : ‖v‖=1) (hv0 : 0≤v 0) :
      |(fderiv ℝ f x-fderiv ℝ f y) v| ≤ (2*A+4*C*(2:ℝ)^(1+α))*d^α := by
    obtain ⟨p,b,hp⟩ := hax (2*d) (by positivity) hxy
    have hinc : closedBall x d ⊆ closedBall x (2*d) := closedBall_subset_closedBall (by linarith)
    have hY (z : SpatialPoint) (hz : z ∈ closedBall y d) : z ∈ closedBall x (2*d) := by
      rw [mem_closedBall] at hz ⊢
      calc dist z x ≤ dist z y+dist y x := dist_triangle _ _ _
           _ ≤ d+d := by rw [dist_comm y x]; exact add_le_add hz le_rfl
           _ = _ := by ring
    have hsp (z : SpatialPoint) (hz0 : 0≤z 0) (hz : closedBall z d ⊆ closedBall x (2*d)) :=
      secant_affine_error f z v hd p b (hp z (hz (mem_closedBall_self hd.le)) hz0)
        (hp _ (hz (unit_step_mem z v hd.le hv.le)) (add_nonneg hz0 (mul_nonneg hd.le hv0)))
    have hdx := secant_error_of_upper_affine_values f x v hd hdR hα hv.le hx hx0 hv0 hax
    have hdy := secant_error_of_upper_affine_values f y v hd hdR hα hv.le hy hy0 hv0 hay
    have hpX := hsp x hx0 hinc
    have hpY := hsp y hy0 hY
    have he : 2*(C*(2*d)^(1+α))/d = (2*C*(2:ℝ)^(1+α))*d^α := by
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hd.le,Real.rpow_add hd,Real.rpow_one]
      field_simp
    rw [he] at hpX hpY
    change |secantInDirection f x v d-fderiv ℝ f x v| ≤ A*d^α at hdx
    change |secantInDirection f y v d-fderiv ℝ f y v| ≤ A*d^α at hdy
    change |fderiv ℝ f x v-fderiv ℝ f y v| ≤ _
    apply abs_le.mpr
    rcases abs_le.mp hpX with ⟨hpXl,hpXu⟩
    rcases abs_le.mp hpY with ⟨hpYl,hpYu⟩
    rcases abs_le.mp hdx with ⟨hdxl,hdxu⟩
    rcases abs_le.mp hdy with ⟨hdyl,hdyu⟩
    constructor <;> linarith
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  by_cases hv0 : 0≤v 0
  · exact forward v hv hv0
  · have hh := forward (-v) (by simp [hv]) (show 0 ≤ -(v 0) by linarith)
    simpa only [map_neg,abs_neg,Real.norm_eq_abs] using hh

end JSPPenrose.FixedAxisFreezing
#print axioms JSPPenrose.FixedAxisFreezing.derivative_holder_of_upper_affine_values
