import JSPPenrose.RepairFactor
import JSPPenrose.RadialDerivative

/-! The Euclidean radial unit vector and its differential away from the origin. -/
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

def radialUnit (x : E) : E := ‖x‖⁻¹ • x

theorem radialUnit_norm (hx : 0 < ‖x‖) : ‖radialUnit x‖ = 1 := by
  rw [radialUnit,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hx).le,inv_mul_cancel₀ hx.ne']

theorem radialUnit_entry (x : E) (i : I) : radialUnit x i = x i / ‖x‖ := by
  simp [radialUnit,div_eq_inv_mul]

theorem part_radial {f : ℝ → ℝ} {c : ℝ} (hx : 0 < ‖x‖)
    (hf : HasDerivAt f c ‖x‖) (i : I) :
    ∂ₑ i (fun z => f ‖z‖) x = c * radialUnit x i := by
  have hn : DifferentiableAt ℝ (fun y : E => ‖y‖) x := (radius_diff hx).differentiableAt
  have hh := hf.comp_hasFDerivAt x hn.hasFDerivAt
  change fderiv ℝ (f ∘ (fun z : E => ‖z‖)) x (spatialDirection i) = _
  rw [hh.fderiv,smul_apply,smul_eq_mul,radialUnit_entry,← partialDerivative_norm
    (norm_pos_iff.mp hx)]
  rfl

theorem radialUnit_diff (hx : 0 < ‖x‖) (j : I) :
    DifferentiableAt ℝ (fun z => radialUnit z j) x := by
  have hp : DifferentiableAt ℝ (fun z : E => z j) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt
  exact ((radius_diff hx).differentiableAt.inv hx.ne').mul hp

theorem part_radialUnit (hx : 0 < ‖x‖) (i j : I) :
    ∂ₑ i (fun z => radialUnit z j) x =
      ((1:CovariantTensor) i j - radialUnit x i * radialUnit x j)/‖x‖ := by
  have hp : DifferentiableAt ℝ (fun z : E => z j) x :=
    (EuclideanSpace.proj (𝕜:=ℝ) j).differentiableAt
  have he : ∂ₑ i (fun z : E => z j) x = (1:CovariantTensor) i j := by
    change fderiv ℝ (EuclideanSpace.proj (𝕜:=ℝ) j) x (spatialDirection i) = _
    rw [(EuclideanSpace.proj (𝕜:=ℝ) j).fderiv]
    simp [spatialDirection,Matrix.one_apply,eq_comm]
  have hn : DifferentiableAt ℝ (fun z : E => ‖z‖⁻¹) x :=
    (radius_diff hx).differentiableAt.inv hx.ne'
  simp only [radialUnit,PiLp.smul_apply,smul_eq_mul]
  rw [partialDerivative_mul hn hp,he,part_radial hx (hasDerivAt_inv hx.ne'),radialUnit_entry]
  field_simp
  ring

end JSPPenrose.RestCorrection
