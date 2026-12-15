module

public import JSPPenrose.DecayProduct

/-!
Constant factors and integer powers preserve the differentiated decay
required for conformal changes. Positive decay rates also give bounded
derivatives after adding a constant background.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open scoped ContDiff Topology Manifold Matrix.Norms.Elementwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem DerivativeDecay.const_smul {field : SpatialPoint → F} {order : ℕ} {rate : ℝ}
    (hfield : DerivativeDecay order rate field) (scalar : ℝ) (smoothRadius : ℝ)
    (hsmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order field point) :
    DerivativeDecay order rate (fun point => scalar • field point) := by
  simpa only [zero_add] using (derivativeDecay_const order scalar).smul hfield smoothRadius
    (fun _ _ => contDiffAt_const) hsmooth

theorem DerivativeDecay.add_const_of_nonneg {field : SpatialPoint → F} {order : ℕ} {rate : ℝ}
    (hfield : DerivativeDecay order rate field) (hrate : 0 ≤ rate) (value : F) (smoothRadius : ℝ)
    (hsmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order field point) :
    DerivativeDecay order 0 (fun point => field point + value) :=
  (hfield.mono_rate hrate).add (derivativeDecay_const order value) smoothRadius hsmooth
    (fun _ _ => contDiffAt_const)

theorem DerivativeDecay.one_add_pow_sub_one {function : SpatialPoint → ℝ} {order : ℕ} {rate : ℝ}
    (hfunction : DerivativeDecay order rate function) (hrate : 0 ≤ rate) (smoothRadius : ℝ)
    (hsmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order function point)
    (power : ℕ) :
    DerivativeDecay order rate (fun point => (1 + function point) ^ power - 1) := by
  induction power with
  | zero =>
    have hzero : (fun point => (1 + function point) ^ 0 - 1) = (0 : SpatialPoint → ℝ) := by
      funext point
      simp
    rw [hzero]
    exact derivativeDecay_zero order rate
  | succ power inductionHypothesis =>
    have hpowerSmooth (point : SpatialPoint) (hpoint : smoothRadius < ‖point‖) :
        ContDiffAt ℝ order (fun x => (1 + function x) ^ power - 1) point :=
      ((contDiffAt_const.add (hsmooth point hpoint)).pow power).sub contDiffAt_const
    have hproduct : DerivativeDecay order rate
        (fun point => function point * ((1 + function point) ^ power - 1)) :=
      (hfunction.mul inductionHypothesis smoothRadius hsmooth hpowerSmooth).mono_rate (by linarith)
    have hsum := (inductionHypothesis.add hfunction smoothRadius hpowerSmooth hsmooth).add hproduct
      smoothRadius (fun point hpoint => (hpowerSmooth point hpoint).add (hsmooth point hpoint))
      (fun point hpoint => (hsmooth point hpoint).mul (hpowerSmooth point hpoint))
    have hequal : (fun point => (1 + function point) ^ (power + 1) - 1) =
        ((fun point => (1 + function point) ^ power - 1) + function) +
          (fun point => function point * ((1 + function point) ^ power - 1)) := by
      funext point
      simp only [Pi.add_apply, pow_succ]
      ring
    rw [hequal]
    exact hsum

theorem DerivativeDecay.pow_sub_one {function : SpatialPoint → ℝ} {order : ℕ} {rate : ℝ}
    (hfunction : DerivativeDecay order rate (fun point => function point - 1))
    (hrate : 0 ≤ rate) (smoothRadius : ℝ)
    (hsmooth : ∀ point : SpatialPoint, smoothRadius < ‖point‖ → ContDiffAt ℝ order function point)
    (power : ℕ) :
    DerivativeDecay order rate (fun point => function point ^ power - 1) := by
  have h := hfunction.one_add_pow_sub_one hrate smoothRadius
    (fun point hpoint => (hsmooth point hpoint).sub contDiffAt_const) power
  have hadd (point : SpatialPoint) : 1 + (function point - 1) = function point := by ring
  simpa only [hadd] using h

end

end JSPPenrose
