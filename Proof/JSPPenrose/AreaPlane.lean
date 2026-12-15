import JSPPenrose.MixedPath

/-! An area density in an orthonormal plane, with a uniform right derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Moments.Velocity.AreaChange
open Feasible
abbrev Coeff := Fin 7 → ℝ
variable {x : Coeff} {s ε M : ℝ}

def entry (b : ℝ) (i j : Fin 7) (s : ℝ) (x : Coeff) :=
  b + 2*s * x i + 2*s*s * x j

def gram (s : ℝ) (x : Coeff) :=
  entry 1 0 3 s x * entry 1 1 4 s x - entry 0 2 5 s x * entry 0 2 5 s x

def jac (s : ℝ) (x : Coeff) := (1 + s * x 6)^4 * Real.sqrt (gram s x)
def rate (x : Coeff) := x 0 + x 1 + 4 * x 6

lemma initial (x : Coeff) : jac 0 x = 1 := by simp [jac,gram,entry]

lemma entry_change (x : Coeff) (b : ℝ) (i j : Fin 7) :
    Change (entry b i j) x (2 * x i) := by
  have h := (Change.const (z:=x) 2).mul Change.param
  apply (((Change.const b).add (h.mul (Change.fixed (continuous_apply i).continuousAt))).add
    ((h.mul Change.param).mul (Change.fixed (continuous_apply j).continuousAt))).congr
  ring

lemma gram_change (x : Coeff) : Change gram x (2 * (x 0 + x 1)) := by
  have h := entry_change x 0 2 5
  apply (((entry_change x 1 0 3).mul (entry_change x 1 1 4)).sub (h.mul h)).congr
  unfold entry
  ring

lemma jac_change (x : Coeff) : Change jac x (rate x) := by
  have h := Change.affine (fun _ : Coeff => 1) (fun x => x 6) (z:=x)
    continuousAt_const (continuous_apply _).continuousAt
  have h4 : Change (fun s (y : Coeff) => (1 + s*y 6)^4) x (4*x 6) := by
    have h' := h.mul h
    simp only [show (4:ℕ) = 2 + 2 from rfl,pow_add,pow_two]
    apply (h'.mul h').congr
    ring
  have h₀ : gram 0 x = 1 := by simp [gram,entry]
  apply (h4.mul ((gram_change x).sqrt (by rw [h₀]; norm_num))).congr
  rw [h₀,Real.sqrt_one,rate]
  ring

end Robinson.Moments.Velocity.AreaChange

end JSPPenrose.FixedProfileJet.ExhaustionData
