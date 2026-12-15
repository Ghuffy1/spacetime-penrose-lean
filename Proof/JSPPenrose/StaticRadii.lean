import JSPPenrose.SpacePartRules

/-! Derivatives of the radial coefficients of the lapse, spatial scaling and connection. -/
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


variable {m s r : ℝ} {y : E}

def potentialAt (m r : ℝ) := m/2 * r⁻¹
def lapseAt (m r : ℝ) := staticLapse (potentialAt m r)
def sizeAt (m r : ℝ) := (1 + potentialAt m r)^2
def timeAt (m r : ℝ) := timeCoeff r (potentialAt m r)
def spaceAt (m r : ℝ) := spaceCoeff r (potentialAt m r)

theorem potential_deriv (m : ℝ) (hr : 0 < r) :
    HasDerivAt (potentialAt m) (-(potentialAt m r)/r) r := by
  have h := (hasDerivAt_inv hr.ne').const_mul (m/2)
  convert h using 1
  · rfl
  unfold potentialAt
  field_simp

theorem lapse_deriv (hr : 0 < r) (hs : 0 ≤ potentialAt m r) :
    HasDerivAt (lapseAt m) (2 * potentialAt m r / (r * (1 + potentialAt m r)^2)) r := by
  have hd := potential_deriv m hr
  have he := ((hasDerivAt_const r (1:ℝ)).sub hd).div ((hasDerivAt_const r (1:ℝ)).add hd)
    (by change 1 + potentialAt m r ≠ 0; positivity)
  convert he using 1
  · rfl
  simp only [Pi.add_apply,Pi.sub_apply]
  field_simp
  ring

theorem size_deriv (m : ℝ) (hr : 0 < r) :
    HasDerivAt (sizeAt m) (-2 * potentialAt m r * (1 + potentialAt m r) / r) r := by
  have hd := ((hasDerivAt_const r (1:ℝ)).add (potential_deriv m hr)).pow 2
  convert hd using 1
  · rfl
  norm_num
  ring

theorem time_deriv (hr : 0 < r) (hs : 0 ≤ potentialAt m r) (hu : potentialAt m r < 1) :
    HasDerivAt (timeAt m) (timeSlope r (potentialAt m r)*r) r := by
  have hd := potential_deriv m hr
  have h₁ := hasDerivAt_const r (1:ℝ)
  have hp := sub_pos.mpr hu
  have hh := (hd.const_mul 2).div ((((hasDerivAt_id' r).pow 2).mul (h₁.sub hd)).mul
    ((h₁.add hd).pow 3)) (by
      change r^2 * (1-potentialAt m r) * (1+potentialAt m r)^3 ≠ 0
      positivity)
  convert hh using 1
  · rfl
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,timeSlope,timeCoeff]
  norm_num
  field_simp
  ring

theorem space_deriv (hr : 0 < r) (hs : 0 ≤ potentialAt m r) :
    HasDerivAt (spaceAt m) (spaceSlope r (potentialAt m r)*r) r := by
  have hd := potential_deriv m hr
  have hh := (hd.const_mul 2).neg.div (((hasDerivAt_id' r).pow 2).mul
    (((hasDerivAt_const r (1:ℝ)).add hd).pow 3)) (by
      change r^2 * (1+potentialAt m r)^3 ≠ 0
      positivity)
  convert hh using 1
  · rfl
  simp only [Pi.add_apply,Pi.neg_apply,Pi.pow_apply,Pi.mul_apply,spaceSlope,spaceCoeff]
  norm_num
  field_simp
  ring

end JSPPenrose.RestCorrection
