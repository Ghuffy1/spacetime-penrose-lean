import JSPPenrose.NormalizeTraceFlux

/-! Spatial ADM charge for a smooth trace-reversed perturbation at fixed metric. -/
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

namespace Dyads
variable {A : Dyads X}

omit [T2Space X] in
lemma coordinate_integral (e : AsymptoticEnd X) (d : SmoothInitialData X)
    (i : I₃) (hr : e.radius < r) :
    Integrable (fun u : SpatialUnitSphere =>
      momentumFluxIntegrand (e.metricInCoordinates d) (e.tensorInCoordinates d)
        i (r • (u : E))) unitSphereArea := by
  apply integrable_on_coordinateSphere _ (e.radius_pos.trans hr) hr
  simpa only [e.chart_target] using e.momentumFluxIntegrand_continuousOn d i

omit [T2Space X] in
lemma flux_shift (h : Matches e d A p) (s : ℝ) (i : I₃) :
    ∀ᶠ r in atTop, admMomentumFlux (e.metricInCoordinates (A.family d s))
        (e.tensorInCoordinates (A.family d s)) i r =
      admMomentumFlux 𝒈 𝒌 i r + s * ((1/2:ℝ) * p i) := by
  filter_upwards [sphere_value _ _ (row_diff h s i),eventually_gt_atTop e.radius] with r he hr
  rw [coordinateSphereIntegral_sub r _ _ (coordinate_integral e (A.family d s) i hr)
    (coordinate_integral e d i hr)] at he
  rw [admMomentumFlux,admMomentumFlux,sub_eq_iff_eq_add.mp he]
  field_simp
  ring

omit [T2Space X] in
theorem charges (h : Matches e d A p) (q : ADMCharges 𝒈 𝒌) (s : ℝ) :
    ∃ q' : ADMCharges (e.metricInCoordinates (A.family d s)) (e.tensorInCoordinates (A.family d s)),
      q'.energy = q.energy ∧ q'.momentum = q.momentum + s • ((1/2:ℝ) • p) := by
  refine ⟨⟨q.energy,q.momentum + s • ((1/2:ℝ) • p),q.energy_limit,?_⟩,rfl,rfl⟩
  intro i
  exact ((q.momentum_limit i).add_const (s * ((1/2:ℝ) * p i))).congr'
    ((flux_shift h s i).mono fun _ he => he.symm)

end Dyads
end Robinson.Normalization

end JSPPenrose.FixedProfileJet.ExhaustionData
