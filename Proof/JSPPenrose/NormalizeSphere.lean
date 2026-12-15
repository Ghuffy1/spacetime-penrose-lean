import JSPPenrose.NormalizeFrame
import JSPPenrose.ConformalFirstOrderCharges

/-! Exact integration of the radial charge terms on large coordinate spheres. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 150000

local notation "E" => SpatialPoint
local notation "P" => ℝ × SpatialPoint
local notation "D" => fderiv ℝ
local notation "𝓕" => cocompact SpatialPoint
variable {x y z p v : E} {L t r c : ℝ}


open AsymptoticEnd EndJet SmoothInitialData Asymptotics
variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {d : SmoothInitialData X} {e : AsymptoticEnd X}
  {R : Potentials d}
local notation "𝐶" => e.toSmoothCoordinateChart
local notation "𝑢" => R.u ∘ e.chart.symm
local notation "𝑌" => e.toSmoothCoordinateChart.vectorInCoordinates R.Y
local notation "ρ" => e.toSmoothCoordinateChart.volumeDensity d
local notation "𝑔" => form e.toSmoothCoordinateChart d
local notation "𝑘" => tensorForm e.toSmoothCoordinateChart d


open Twist.FlatTest
variable [T2Space X]
attribute [local instance] normalMeasurable normalBorel

variable {V : SpatialVectorField X} {x₀ : X}
local notation "δ" => mvfderiv (I := 𝓡∂ 3)

variable {f g : X → ℝ} {a : E → ℝ}
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

variable {U W : SpatialVectorField X} {p₀ : X}
local notation "I₃" => SpatialIndex


local notation "𝒈" => e.metricInCoordinates d
local notation "𝒌" => e.tensorInCoordinates d
variable {s : ℝ}

lemma sphere_value (f : E → ℝ) (c : ℝ)
    (h : ∀ᶠ z in 𝓕, ‖z‖^2 * f z = c) :
    ∀ᶠ r in atTop, coordinateSphereIntegral r f = 4 * Real.pi * c := by
  filter_upwards [far _ h,eventually_gt_atTop (0:ℝ)] with r hr hp
  have he : coordinateSphereIntegral r f =
      coordinateSphereIntegral r (fun _ => c / r ^ 2) := by
    unfold coordinateSphereIntegral
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro u
    dsimp only
    have hn : ‖r • (u : E)‖ = r := by rw [norm_smul,Real.norm_of_nonneg hp.le];simp
    have hh := hr (r • (u : E)) hn.ge
    rw [hn] at hh
    rw [eq_div_iff (sq_pos_of_pos hp).ne',mul_comm]
    exact hh
  rw [he,coordinateSphereIntegral_const]
  field_simp

lemma radial_coulomb (hz : 3 < ‖z‖) : ‖z‖^2 * radialDerivative coulomb z = -1 := by
  have hp : 0 < ‖z‖ := by linarith
  have he (i : I₃) : partialDerivative i coulomb z * (z i / ‖z‖) =
      (-(‖z‖⁻¹^3) / ‖z‖) * (z i * z i) := by
    rw [partialDerivative,(coulomb_diff hz).fderiv,smul_apply,smul_eq_mul,innerSL_apply_apply,
      real_inner_comm,basis_inner]
    ring
  simp only [radialDerivative,he,← Finset.mul_sum,← norm_components]
  field_simp

def radialStress (p : E) (i : I₃) (z : E) :=
  ∑ j, ⟪stress p (Mean.force 1 z) (spatialDirection i),spatialDirection j⟫ * (z j / ‖z‖)

lemma radial_momentum (p : E) (i : I₃) (hz : 3 < ‖z‖) :
    ‖z‖^2 * radialStress p i z = p i := by
  have hp : 0 < ‖z‖ := by linarith
  have he : radialStress p i z = ⟪z,stress p (Mean.force 1 z) (spatialDirection i)⟫ / ‖z‖ := by
    rw [radialStress,dot_components,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm,basis_inner]
    ring
  rw [he,radial_stress,real_inner_comm (spatialDirection i),basis_inner,
    show ∀ a : ℝ, ‖z‖ ^ 2 * (p i * a / ‖z‖) = p i * (‖z‖ * a) from
      fun a => by field_simp,force_value hz,mul_one]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
