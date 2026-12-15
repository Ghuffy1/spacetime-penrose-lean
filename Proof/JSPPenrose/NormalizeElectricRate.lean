import JSPPenrose.NormalizeDensity

/-! The electric density is little-o of inverse radius without an assumed mass coefficient. -/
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

lemma lower_electric (R : Potentials d) (hy : z ∈ e.chart.target) :
    𝑔 z (𝐶.vectorInCoordinates (electric R) z) = D (R.u ∘ e.chart.symm) z + 𝑘 z (𝐶.vectorInCoordinates R.Y z) := by
  apply ContinuousLinearMap.ext
  intro w
  change form 𝐶 d z _ w = D (R.u ∘ 𝐶.chart.symm) z w +
    tensorForm 𝐶 d z (𝐶.vectorInCoordinates R.Y z) w
  rw [form_at,tensor_at,𝐶.inverseDifferential_vectorInCoordinates (electric R) hy,
    𝐶.inverseDifferential_vectorInCoordinates R.Y hy,electric_pair,Potentials.force,
    partial_scalar 𝐶 hy ((R.lapse _).mdifferentiableAt (by simp))]

lemma electric_small (hd : e.HasRequiredDecay d) (h : Falloff (𝑢) t) (k : Falloff 𝑌 v) :
    𝐶.vectorInCoordinates (electric R) =o[𝓕] fun z => ‖z‖⁻¹ := by
  have ha : D (𝑢) =o[𝓕] low :=
    little_weight (u := fun z => scale ‖z‖)
      (large.mono fun _ hz => scale_pos (zero_lt_one.trans_le hz)) h.slope
  have hb := little_big (tensor_rates hd).1 (k.limit.isBigO_one ℝ)
  simp only [mul_one] at hb
  apply (raise_big (form_regular hd).1 _).trans_isLittleO
  apply (ha.add hb).trans_isBigO low_le |>.congr' _ EventuallyEq.rfl
  exact (far_target e).mono fun z hz => (lower_electric R hz).symm

lemma raw_limit (hd : e.HasRequiredDecay d) (h : Falloff (𝑢) t) (k : Falloff 𝑌 v) :
    Tendsto (fun z => ‖z‖ * ‖rawFlux e R z‖) 𝓕 (𝓝 0) := by
  let V := 𝐶.vectorInCoordinates (electric R)
  have hl : Tendsto (fun z => ‖z‖ * ‖V z‖) 𝓕 (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [large,(electric_small hd h k).bound (half_pos he)] with z hz hh
    have hp := zero_lt_one.trans_le hz
    rw [dist_zero_right,Real.norm_of_nonneg (by positivity),mul_comm]
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_mul_inv,le_div_iff₀ hp] at hh
    exact hh.trans_lt (half_lt_self he)
  have hx := (density_rates hd).limit.norm.mul hl
  rw [mul_zero] at hx
  exact hx.congr fun z => by rw [rawFlux,norm_smul,mul_left_comm]

end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
