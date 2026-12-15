import JSPPenrose.ShiftNormal

/-! The vacuum equations for graphs under the pointwise slope test on an open patch. -/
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


variable {x : E} {Y : E → E} {m s r : ℝ}

variable {t : E → ℝ} {N : E → V}

variable {p : E} {γ : ℝ} {P : E → E}

structure SpacelikePatch (m γ : ℝ) (t : E → ℝ) (Y P : E → E) (x : E) : Prop where
  time : ContDiffAt ℝ ∞ t x
  space : ContDiffAt ℝ ∞ Y x
  tilt : ContDiffAt ℝ ∞ P x
  point : ExteriorPoint m (Y x)
  slope : SliceSlope t Y γ (P x) x

theorem patch_regular (h : ∀ᶠ z in 𝓝 x, SpacelikePatch m γ t Y P z) :
    RegularSlice (spaceFrame m γ t Y P) x := by
  have a := h.self_of_nhds
  exact param_regular a.point (shift_smooth a.point a.slope.small a.space a.tilt)
    (h.mono fun _ b => ⟨b.time,b.space,shift_basis b.point b.slope⟩)

theorem patch_vacuum (h : ∀ᶠ z in 𝓝 x, SpacelikePatch m γ t Y P z) :
    energyDensity (spaceFrame m γ t Y P).metric (spaceFrame m γ t Y P).form x = 0 ∧
    ∀ i, momentumDensity (spaceFrame m γ t Y P).metric (spaceFrame m γ t Y P).form x i = 0 := by
  have a := h.self_of_nhds
  exact param_vacuum a.point (shift_smooth a.point a.slope.small a.space a.tilt)
    (h.mono fun _ b => ⟨b.time,b.space,shift_basis b.point b.slope⟩)

end JSPPenrose.RestCorrection
