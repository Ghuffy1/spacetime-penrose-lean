import JSPPenrose.BoostPotential
import JSPPenrose.CoulombFlux

/-! The ellipsoidal flux integral via a volume change of variables. -/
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

theorem Boost.integral_transform {f : E → ℝ} (hi : Integrable f) :
    Integrable (f ∘ b.spatial) ∧
      (∫ x, f (b.spatial x)) = b.γ⁻¹ * ∫ y, f y := by
  have hd : b.spatial.toLinearMap.det ≠ 0 := b.determinant.symm ▸ b.future.ne'
  have he : Measure.map b.spatial volume = ENNReal.ofReal b.γ⁻¹ • volume := by
    have hm := Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd
    rw [b.determinant,abs_of_pos (inv_pos.mpr b.future)] at hm
    exact hm
  have hv : Integrable f (Measure.map b.spatial volume) := by
    rw [he]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hv.comp_measurable b.spatial.continuous.measurable,?_⟩
  rw [← integral_map b.spatial.continuous.measurable.aemeasurable hv.aestronglyMeasurable,
    he,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr b.future).le,smul_eq_mul]

def Boost.field (b : Boost) : E → CartesianPoint := radialVector (weight ∘ b.spatial)

theorem Boost.field_smooth : ContDiff ℝ ∞ b.field :=
  radial_smooth (weight_smooth.comp b.spatial.contDiff)

theorem Boost.field_total :
    Integrable (spatialDivergence b.field) ∧
    (∫ x, spatialDivergence b.field x) = b.γ⁻¹ * (4 * Real.pi) := by
  have he : spatialDivergence b.field = spatialDivergence (radialVector weight) ∘ b.spatial :=
    funext (radial_div_comp weight_smooth b.spatial)
  rw [he,← weight_total]
  exact b.integral_transform weight_integrable

theorem Boost.field_flux :
    Tendsto (fun r => coordinateSphereIntegral r (radialContraction b.field)) atTop
      (𝓝 (b.γ⁻¹ * (4 * Real.pi))) := by
  rw [← b.field_total.2]
  exact whole_space_flux b.field_smooth b.field_total.1

theorem Boost.field_entry (i : I) (x : E) : b.field x i = b.potential x ^ 3 * x i := rfl

end JSPPenrose.RestCorrection
