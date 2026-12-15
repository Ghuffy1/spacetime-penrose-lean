module

public import JSPPenrose.ConformalEndCompleteness
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Data.Nat.Choose.Sum

/-!
Differentiated decay for scalar and vector-valued functions on the
asymptotic coordinate space. The tensor specialization agrees with the
existing decay predicate used in the original hypotheses.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Set
open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def DerivativeDecay (order : ℕ) (rate : ℝ) (function : SpatialPoint → F) : Prop :=
  ∃ constant > (0 : ℝ), ∃ radius > (0 : ℝ),
    ∀ derivativeOrder ≤ order, ∀ point : SpatialPoint, radius < ‖point‖ →
      ‖iteratedFDeriv ℝ derivativeOrder function point‖ ≤
        constant * ‖point‖ ^ (-(rate + (derivativeOrder : ℝ)))

theorem tensorDecay_iff_derivativeDecay (order : ℕ) (rate : ℝ) (field : TensorField) :
    TensorDecay order rate field ↔ DerivativeDecay order rate field := Iff.rfl

theorem DerivativeDecay.mono_order {function : SpatialPoint → F} {rate : ℝ} {first second : ℕ}
    (horder : first ≤ second) (hdecay : DerivativeDecay second rate function) :
    DerivativeDecay first rate function := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  exact ⟨constant, hc, radius, hr, fun n hn point hpoint => hbound n (hn.trans horder) point hpoint⟩

theorem derivativeDecay_zero (order : ℕ) (rate : ℝ) :
    DerivativeDecay order rate (0 : SpatialPoint → F) := by
  refine ⟨1, by norm_num, 1, by norm_num, ?_⟩
  intro n _ point _
  simp only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero, one_mul]
  exact Real.rpow_nonneg (norm_nonneg _) _

theorem DerivativeDecay.mono_rate {function : SpatialPoint → F} {order : ℕ} {first second : ℝ}
    (hrate : first ≤ second) (hdecay : DerivativeDecay order second function) :
    DerivativeDecay order first function := by
  obtain ⟨constant, hc, radius, hr, hbound⟩ := hdecay
  refine ⟨constant, hc, max radius 1, hr.trans_le (le_max_left _ _), ?_⟩
  intro n hn point hpoint
  apply (hbound n hn point ((le_max_left _ _).trans_lt hpoint)).trans
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.rpow_le_rpow_of_exponent_le ((le_max_right _ _).trans hpoint.le)
  linarith

theorem derivativeDecay_const (order : ℕ) (value : F) :
    DerivativeDecay order 0 (fun _ : SpatialPoint => value) := by
  refine ⟨‖value‖ + 1, by positivity, 1, by norm_num, ?_⟩
  intro n _ point hpoint
  by_cases hn : n = 0
  · subst n
    simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, add_zero, neg_zero, Real.rpow_zero, mul_one]
    linarith
  · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)

theorem DerivativeDecay.add {first second : SpatialPoint → F} {order : ℕ} {rate : ℝ}
    (hfirst : DerivativeDecay order rate first) (hsecond : DerivativeDecay order rate second)
    (smoothRadius : ℝ)
    (hfirstSmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order first point)
    (hsecondSmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order second point) :
    DerivativeDecay order rate (first + second) := by
  obtain ⟨firstConstant, hfirstConstant, firstRadius, hfirstRadius, hfirstBound⟩ := hfirst
  obtain ⟨secondConstant, hsecondConstant, secondRadius, _, hsecondBound⟩ := hsecond
  refine ⟨firstConstant + secondConstant, add_pos hfirstConstant hsecondConstant,
    max firstRadius (max secondRadius smoothRadius), hfirstRadius.trans_le (le_max_left _ _), ?_⟩
  intro n hn point hpoint
  have hfirstPoint := (le_max_left _ _).trans_lt hpoint
  have hsecondPoint := (le_max_left secondRadius smoothRadius).trans_lt
    ((le_max_right _ _).trans_lt hpoint)
  have hsmoothPoint := (le_max_right secondRadius smoothRadius).trans_lt
    ((le_max_right _ _).trans_lt hpoint)
  rw [iteratedFDeriv_add_apply
    ((hfirstSmooth point hsmoothPoint).of_le (by exact_mod_cast hn))
    ((hsecondSmooth point hsmoothPoint).of_le (by exact_mod_cast hn))]
  apply (norm_add_le _ _).trans
  rw [add_mul]
  exact add_le_add (hfirstBound n hn point hfirstPoint) (hsecondBound n hn point hsecondPoint)

theorem DerivativeDecay.iteratedFDeriv_tendsto_zero {function : SpatialPoint → F}
    {order derivativeOrder : ℕ} {rate : ℝ} (hdecay : DerivativeDecay order rate function)
    (horder : derivativeOrder ≤ order) (hrate : 0 < rate) :
    Tendsto (iteratedFDeriv ℝ derivativeOrder function) (cocompact SpatialPoint) (𝓝 0) := by
  obtain ⟨constant, _, radius, _, hbound⟩ := hdecay
  apply squeeze_zero_norm'
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop radius] with point hpoint
    exact hbound derivativeOrder horder point hpoint
  · have hexponent : 0 < rate + (derivativeOrder : ℝ) := by positivity
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop hexponent).comp tendsto_norm_cocompact_atTop).const_mul constant

theorem DerivativeDecay.tendsto_zero {function : SpatialPoint → F} {order : ℕ} {rate : ℝ}
    (hdecay : DerivativeDecay order rate function) (hrate : 0 < rate) :
    Tendsto function (cocompact SpatialPoint) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (hdecay.iteratedFDeriv_tendsto_zero (Nat.zero_le order) hrate).norm
  simpa only [norm_iteratedFDeriv_zero, norm_zero] using h

end

end JSPPenrose
