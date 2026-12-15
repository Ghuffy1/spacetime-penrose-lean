import JSPPenrose.StaticRicci

/-! The coefficients of the Ricci contraction for the isotropic Schwarzschild spacetime. -/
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

def timeCoeff (r s : ℝ) := 2*s/(r^2*(1-s)*(1+s)^3)
def spaceCoeff (r s : ℝ) := -(2*s)/(r^2*(1+s)^3)

def timeSlope (r s : ℝ) :=
  timeCoeff r s/r^2 * (-3 - s/(1-s) + 3*s/(1+s))

def spaceSlope (r s : ℝ) :=
  spaceCoeff r s/r^2 * (-3 + 3*s/(1+s))

def schwarzJet (y : E) (s : ℝ) : StaticJet where
  y := y
  a := timeCoeff ‖y‖ s
  b := spaceCoeff ‖y‖ s
  a₀ := timeCoeff ‖y‖ s / (1+s)^2
  b₀ := spaceCoeff ‖y‖ s / (1+s)^2
  a₁ := timeSlope ‖y‖ s / (1+s)^2
  b₁ := spaceSlope ‖y‖ s / (1+s)^2

theorem time_vacuum (hy : 0 < ‖y‖) (hs : 0 ≤ s) (hu : s < 1) :
    (schwarzJet y s).timeRic = 0 := by
  have hl : 0 < 1-s := by linarith
  simp only [StaticJet.timeRic,schwarzJet,timeSlope,timeCoeff,spaceCoeff]
  field_simp
  ring

theorem space_vacuum (hy : 0 < ‖y‖) (hs : 0 ≤ s) (hu : s < 1) :
    (schwarzJet y s).spaceRic = 0 := by
  have hl : 0 < 1-s := by linarith
  simp only [StaticJet.spaceRic,schwarzJet,spaceSlope,timeCoeff,spaceCoeff]
  field_simp
  ring

theorem ray_vacuum (hy : 0 < ‖y‖) (hs : 0 ≤ s) (hu : s < 1) :
    (schwarzJet y s).rayRic = 0 := by
  have hl : 0 < 1-s := by linarith
  simp only [StaticJet.rayRic,schwarzJet,timeSlope,spaceSlope,timeCoeff,spaceCoeff]
  field_simp
  ring

theorem schwarz_vacuum (hy : 0 < ‖y‖) (hs : 0 ≤ s) (hu : s < 1) :
    RicciFlat (schwarzJet y s).curve :=
  StaticJet.ricci_flat _ (time_vacuum hy hs hu) (space_vacuum hy hs hu) (ray_vacuum hy hs hu)

end JSPPenrose.RestCorrection
