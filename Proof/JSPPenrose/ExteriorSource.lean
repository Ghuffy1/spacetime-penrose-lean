import JSPPenrose.ExteriorRemainder
import JSPPenrose.ExteriorEnergy

/-! On the tensor-free end the lower order terms can be separated without an estimate on either of the differentiated inputs. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace JSPPenrose.FixedProfileJet.Exterior
open Set Filter Metric Matrix Elliptic CoupledWarp AsymptoticEnd
open scoped Topology ContDiff RealInnerProductSpace Matrix.Norms.Elementwise

variable (D : Parameters)

def Parameters.source (s : State) (v : CartesianPoint) (H : CovariantTensor) (q r : ℝ) :=
  D.δ * energy D.n D.hn s v H + D.remainder s s.2.2 q r

theorem Parameters.source_eq (s : State) (v : CartesianPoint) (H : CovariantTensor) (q r : ℝ) :
    vol s * scalarLoad s.1⁻¹ 0 D.n D.hn 0 D.δ D.τ D.ε D.size (D.κ*q) q r D.penalty (full s v H) =
      D.source s v H q r := by
  rw [scalarLoad,show min (1:ℝ) (4-0) = 1 by norm_num,one_mul,slope_ratio]
  unfold source energy remainder factor lossAmplitude weight
  let W := conformalWeight s.1⁻¹ D.n D.hn (reduced s)
  let h := height s.1⁻¹ D.n D.hn (reduced s)
  let b := fluxWeight s.1⁻¹ D.n D.hn (reduced s)
  let a := slopeSq s.1⁻¹ s.2.2
  let Q := quadratic s.1⁻¹ 0 D.n D.hn (full s v H)
  have eq : D.δ * D.τ * profileLapse D.n h * a /
      Real.sqrt (denominator s.1⁻¹ D.n D.hn (reduced s)) = D.δ * D.τ * b * a := by
    unfold b fluxWeight h
    ring
  change vol s * (W * (D.δ * Q + D.κ*q +
    D.δ * D.τ * profileLapse D.n h * a / Real.sqrt (denominator s.1⁻¹ D.n D.hn (reduced s)) -
    D.penalty (D.n * (h+D.ε)) * D.size * (q + b^2 * a * r))) = _
  rw [eq]
  unfold b W Q a h
  ring

theorem energy_scale (s : State) (a : ℝ) (v : CartesianPoint) (H : CovariantTensor) :
    energy D.n D.hn s (a • v) (a • H) = a^2 * energy D.n D.hn s v H := by
  have eq := stretch_quadratic s.1⁻¹ 0 D.n D.hn a (full s v H)
  rw [smul_zero] at eq
  unfold energy
  rw [show full s (a • v) (a • H) = stretch a (full s v H) from rfl,eq]
  ring

theorem Parameters.normalize_source (s : State) (a : ℝ) (v : CartesianPoint)
    (H : CovariantTensor) (q r : ℝ) :
    D.source s v H q r / a^2 =
      D.δ * energy D.n D.hn s (a⁻¹ • v) (a⁻¹ • H) +
        D.remainder s (a⁻¹ • s.2.2) (q/a^2) r := by
  have e := energy_scale D s a⁻¹ v H
  have m := D.remainder_scale s a⁻¹ s.2.2 q r
  rw [inv_pow,← div_eq_inv_mul] at m
  rw [source,e,m,inv_pow]
  ring

end JSPPenrose.FixedProfileJet.Exterior
