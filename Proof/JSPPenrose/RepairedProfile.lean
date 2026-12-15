import JSPPenrose.RepairedMetric

/-! Full finite-order decay and identification of the leading term after the radial correction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "I" => SpatialIndex
local notation "∂ₑ" => partialDerivative


variable {B C t m R ε r : ℝ} {x : E}

variable {s : ℝ} {g k : TensorField}


theorem repaired_scaling (m R ε : ℝ) (ht : 0 < t) (z : E) :
    repairedMetric m R ε (t⁻¹ • z) - 1 = (t^1) • tailProfile m R ε t z := by
  rw [repairedMetric,staticMetric,staticFactor,smul_smul,← mul_pow,tailAmplitude_value m R ε ht,
    ← staticFactor,staticFactor_eq,add_smul,one_smul,add_sub_cancel_left,tailProfile,pow_one,
    smul_smul,mul_assoc]

theorem repaired_profile (m R ε : ℝ) :
    EndProfile 1 (fun z => repairedMetric m R ε z - 1) (tailProfile m R ε) :=
  ⟨tailProfile_smooth m R ε,1,one_pos,fun _ ht x _ => repaired_scaling m R ε ht x⟩

theorem repaired_decay (m R ε : ℝ) (n : ℕ) :
    TensorDecay n 1 (fun z => repairedMetric m R ε z - 1) := by
  simpa only [tensorDecay_iff_derivativeDecay,Nat.cast_one] using
    (repaired_profile m R ε).decay n

def restBoost (m : ℝ) (hm : 0 < m) : Boost :=
  ⟨m,1,0,hm,one_pos,by simp⟩

theorem repaired_leading (m R ε : ℝ) (hm : 0 < m+2*ε) (z : E) :
    tailProfile m R ε 0 z = (restBoost (m+2*ε) hm).scaledMetric 0 z := by
  let b := restBoost (m+2*ε) hm
  have he : b.radius z = ‖z‖ := by
    rw [Boost.radius,Boost.spatial_apply]
    simp [b,restBoost]
  have ha : tailAmplitude m R ε 0 z = b.scale z := by
    rw [tailAmplitude,Boost.scale,he]
    change potentialAt m ‖z‖ + _ = (m+2*ε)/2 * ‖z‖⁻¹
    simp only [potentialAt,mul_zero,add_zero,zero_mul,mul_one,div_eq_mul_inv]
    ring
  ext i j
  change tailProfile m R ε 0 z i j = b.scaledMetric 0 z i j
  simp only [tailProfile,ha,Matrix.smul_apply,smul_eq_mul,Boost.scaledMetric,Matrix.of_apply,
    show b.p = 0 from rfl,PiLp.zero_apply,mul_zero,add_zero,mul_assoc]

end JSPPenrose.RestCorrection
