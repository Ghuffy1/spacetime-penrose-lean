import JSPPenrose.SphereFluxLimits
import JSPPenrose.BoostLinearForms

/-! ADM normalizations of the leading terms in the boosted chart. -/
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


variable (b : Boost)

theorem Boost.energy_leading_limit :
    FluxLimit (energyFluxIntegrand (toTensor b.leadingMetric))
      ((b.m*b.γ)*(16*Real.pi)) := by
  have he : FluxLimit (radialContraction b.field) (b.γ⁻¹ * (4*Real.pi)) := b.field_flux
  have ht := (he.scale (4*b.m*b.γ^2)).near b.energy_leading_integrand
  have hp := b.future
  rwa [show 4*b.m*b.γ^2 * (b.γ⁻¹ * (4*Real.pi)) = b.m*b.γ*(16*Real.pi) by
    field_simp
    ring] at ht

theorem Boost.momentum_leading_limit (i : I) :
    FluxLimit (radialContraction (fluxRows b.leadingTensor i))
      ((b.m*b.p i)*(8*Real.pi)) := by
  have he : FluxLimit (radialContraction b.field) (b.γ⁻¹ * (4*Real.pi)) := b.field_flux
  have ht := (FluxLimit.radial_mix b.field_smooth.continuous
    (skew_smooth b.p b.regular i).continuous he (skew_limit b.p b.regular i)
    (2*b.m*b.γ*b.p i) (2*b.m*b.γ)).near (b.momentum_leading_integrand i)
  have hp := b.future
  rwa [show 2*b.m*b.γ*b.p i * (b.γ⁻¹ * (4*Real.pi)) + 2*b.m*b.γ*0 =
    b.m*b.p i*(8*Real.pi) by
      rw [mul_zero,add_zero]
      field_simp
      ring] at ht

end JSPPenrose.RestCorrection
