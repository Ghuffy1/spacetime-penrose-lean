import JSPPenrose.EndNormalFlux

/-! Differential of the Killing norm paired against the physical orbit form. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Twist

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

variable [T2Space X]
local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

open scoped Develop.Instances
open AsymptoticEnd
variable {e : AsymptoticEnd X} {L : ℝ} {y : SpatialPoint} {p : X}

open Develop
local notation "E" => SpatialPoint
local notation "Λ" => Develop.Dual SpatialPoint

variable {ℓ : Λ}

variable {g : E → ℝ} {c : ℝ}

local notation "C" => AsymptoticEnd.toSmoothCoordinateChart e

omit [T2Space X] in
lemma orbit_electric (H : Equations R) (hz : Vanishes R (e.chart.symm y))
    (hn : 0 < R.N (e.chart.symm y)) (hy : y ∈ e.chart.target) (w : E) :
    orbitForm (state e R y) ((C).vectorInCoordinates (electric R) y) w =
    R.u (e.chart.symm y) * fderiv ℝ (R.N ∘ e.chart.symm) y w / (2 * R.N (e.chart.symm y)) := by
  let x := e.chart.symm y
  have hh := H.project (x := x) ((C).inverseDifferential y w)
  have hc : current R x = 0 := hz _
  rw [projected_pair,hc,map_zero,zero_apply,sub_zero,aligned,
    d.metric.symm x (electric R x) (R.Y x)] at hh
  rw [orbitForm_apply,gap_state hy]
  change _ = R.u x * fderiv ℝ (R.N ∘ (C).chart.symm) y w / (2 * R.N x)
  rw [partial_scalar C hy ((R.regular _).mdifferentiableAt (by simp))]
  simp only [state,form_at,(C).inverseDifferential_vectorInCoordinates R.Y hy,
    (C).inverseDifferential_vectorInCoordinates (electric R) hy]
  let v := (C).inverseDifferential y w
  change d.metric.inner x (electric R x) v +
    d.metric.inner x (R.Y x) (electric R x) * d.metric.inner x (R.Y x) v / R.N x =
    R.u x * mvfderiv (I := 𝓡∂ 3) R.N x v / (2 * R.N x)
  change 0 < R.N x at hn
  rw [hh]
  field_simp
  ring

end Robinson.Twist

end JSPPenrose.FixedProfileJet.ExhaustionData
