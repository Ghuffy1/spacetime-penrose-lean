import JSPPenrose.NormalizeElectricRate

/-! The electric error in the conformal charge flux tends to zero by the original decay rates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Normalization
open SmoothFlow Develop ContinuousLinearMap Twist Mean RestCorrection
open scoped Develop.Instances RealInnerProductSpace
set_option maxHeartbeats 720000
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

def energy (e : AsymptoticEnd X) (R : Potentials d) (z : E) :=
  raiseDensity e d z (energyField (R.u ∘ e.chart.symm) z) + coulomb z • rawFlux e R z

lemma coulomb_error (hd : e.HasRequiredDecay d) (h : Falloff (𝑢) t) (k : Falloff 𝑌 v) :
    Tendsto (surface (fun z => coulomb z • rawFlux e R z)) 𝓕 (𝓝 0) := by
  apply negligible
  apply (raw_limit hd h k).congr'
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop (3 : ℝ)] with z hz
  have hp : 0 < ‖z‖ := by linarith
  rw [norm_smul,coulomb_value hz.le,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  field_simp

theorem energy_flux (hd : e.HasRequiredDecay d) (h : Falloff (𝑢) t) (k : Falloff 𝑌 v) :
    Tendsto (flux (energy e R)) atTop (𝓝 (4 * Real.pi * t)) := by
  have he := (energy_profile h.limit).transport (raised hd)
  have ht := he.add (coulomb_error hd h k)
  rw [add_zero] at ht
  apply flux_limit
  · filter_upwards [far_target e,h.regular] with z hz hh0
    have hh : ContinuousAt (𝑢) z := hh0.continuousAt
    exact ((raise_regular (d := d) hz).continuousAt.clm_apply
      (hh.smul (Mean.force_smooth 1).continuous.continuousAt)).add
      (coulomb_smooth.continuous.continuousAt.smul (raw_smooth (R := R) hz).continuousAt)
  exact ht.congr fun z => by simp only [surface,energy,inner_add_right,mul_add]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
