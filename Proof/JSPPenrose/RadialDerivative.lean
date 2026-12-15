import JSPPenrose.SpinCommutator

/-! The scalar and vector chain rules at an exterior point of the spatial map. -/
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

theorem part_radius {f : ℝ → ℝ} {c : ℝ} (hY : DifferentiableAt ℝ Y x)
    (hy : 0 < ‖Y x‖) (hf : HasDerivAt f c ‖Y x‖) (i : I) :
    ∂ᵥ i (fun z => f ‖Y z‖) x =
      c * (‖Y x‖⁻¹ * ⟪Y x,∂ᵥ i Y x⟫) := by
  have hh := hf.comp_hasFDerivAt x ((radius_diff hy).comp x hY.hasFDerivAt)
  change fderiv ℝ (f ∘ ((fun z : E => ‖z‖) ∘ Y)) x (spatialDirection i) = _
  rw [hh.fderiv]
  rfl

theorem part_radius_vector {f : ℝ → ℝ} {c : ℝ} (hY : DifferentiableAt ℝ Y x)
    (hy : 0 < ‖Y x‖) (hf : HasDerivAt f (c * ‖Y x‖) ‖Y x‖)
    {v : V} {u : ℝ} (hu : 0 < u) (i : I) (hv : v.2 = u • ∂ᵥ i Y x) :
    ∂ᵥ i (fun z => f ‖Y z‖ • Y z) x =
      radialLin (Y x) (f ‖Y x‖ / u) (c / u) v := by
  have hd : DifferentiableAt ℝ (fun z => f ‖Y z‖) x :=
    hf.differentiableAt.comp x ((radius_diff hy).differentiableAt.comp x hY)
  rw [space_smul hd hY,part_radius hY hy hf,radialLin,hv,real_inner_smul_right,smul_smul,
    div_mul_cancel₀ _ hu.ne']
  rw [show c/u * (u * ⟪Y x,∂ᵥ i Y x⟫) = c * ‖Y x‖ * (‖Y x‖⁻¹ * ⟪Y x,∂ᵥ i Y x⟫)
    by field_simp,add_comm]

end JSPPenrose.RestCorrection
