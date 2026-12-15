import JSPPenrose.SliceVacuum

/-! Connection of a static isotropic spacetime in an orthonormal frame. -/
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

local notation "V" => World
local notation "∂ᵥ" => spacePart


variable {a b c d : ℝ} {y : E}

def spin (α β : E) (v w : V) : V :=
  (v.1 * ⟪α,w.2⟫, (v.1 * w.1) • α + ⟪β,w.2⟫ • v.2 - ⟪v.2,w.2⟫ • β)

theorem spin_skew (α β : E) (v w u : V) :
    lor (spin α β v w) u + lor (spin α β v u) w = 0 := by
  simp only [spin,lor,inner_add_left,inner_sub_left,real_inner_smul_left]
  ring

theorem spin_left_add (α β : E) (v w u : V) :
    spin α β (v+w) u = spin α β v u + spin α β w u := by
  apply Prod.ext
  · simp [spin,add_mul]
  · simp only [spin,Prod.snd_add,Prod.fst_add,inner_add_left]
    module

theorem spin_right_add (α β : E) (u v w : V) :
    spin α β u (v+w) = spin α β u v + spin α β u w := by
  apply Prod.ext
  · simp [spin,inner_add_right,mul_add]
  · simp only [spin,Prod.snd_add,Prod.fst_add,inner_add_right]
    module

theorem spin_left_smul (α β : E) (t : ℝ) (v w : V) :
    spin α β (t • v) w = t • spin α β v w := by
  apply Prod.ext
  · simp [spin,mul_assoc]
  · simp only [spin,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,smul_eq_mul]
    module

theorem spin_right_smul (α β : E) (t : ℝ) (v w : V) :
    spin α β v (t • w) = t • spin α β v w := by
  apply Prod.ext
  · simp [spin,real_inner_smul_right,mul_left_comm]
  · simp only [spin,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul]
    module

theorem spin_coeff_add (α β A B : E) (v w : V) :
    spin (α+A) (β+B) v w = spin α β v w + spin A B v w := by
  apply Prod.ext
  · simp [spin,inner_add_left,mul_add]
  · simp only [spin,Prod.snd_add,inner_add_left]
    module

theorem spin_coeff_smul (α β : E) (t : ℝ) (v w : V) :
    spin (t • α) (t • β) v w = t • spin α β v w := by
  apply Prod.ext
  · simp [spin,real_inner_smul_left,mul_left_comm]
  · simp only [spin,Prod.smul_snd,real_inner_smul_left]
    module

end JSPPenrose.RestCorrection
