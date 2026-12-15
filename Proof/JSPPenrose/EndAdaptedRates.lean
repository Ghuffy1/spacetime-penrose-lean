import JSPPenrose.EndAdaptedDifferential
import JSPPenrose.EndFalloffAxes

/-! First derivative decay of the exact static orbit metric in normalized coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace Robinson.Restriction

open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000

local notation "E" => SpatialPoint

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
variable {o : X} {z : E}

open Patch.Chart Twist


open scoped Develop.Instances
set_option synthInstance.maxHeartbeats 155000

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {P : Static M} {S : Slice P} {i : M → X}
  (O : Restriction S R i)



open Develop
variable {e : AsymptoticEnd X} {m u : ℝ} {v : E}
  (A : StationaryEnd e R u v) (hm : 0 < m)

local notation "J" => axesMap (stationaryBoost A hm)
local notation "D" => O.adapted e.toSmoothCoordinateChart J

lemma adapted_orbit (hz : z ∈ (D).chart.target) :
    form D P.h z = Develop.transport (J).symm.toContinuousLinearMap
      (orbitForm (state e R ((J).symm z))) := by
  have ht : (J).symm z ∈ e.toSmoothCoordinateChart.chart.target := hz.2.1
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  rw [O.adapted_form _ _ hz,Develop.transport_apply,orbitForm_apply,gap_state (e := e) ht]
  simp only [state,form_at,e.toSmoothCoordinateChart.inverseDifferential_vectorInCoordinates R.Y ht]
  rfl

variable [T2Space X]
variable (he : ∀ᶠ x in cocompact X, x ∈ Set.range i)
include he

theorem adapted_far : ∀ᶠ z in cocompact E, z ∈ (D).chart.target := by
  have ht := tends_axes (J).symm
  have hh := e.inverse_tendsto_cocompact d A.decay
  filter_upwards [ht.eventually (far_target e),(hh.comp ht).eventually he] with z hz hy
  exact (O.adapted_target _ _ z).mpr ⟨hz,hy⟩

theorem static_rates : Falloff (form D P.h) (euclidean E) := by
  have h := A.original.comp (smooth_orbit (by rw [A.normalized]; norm_num))
  have hs := (h.pre (J).symm).comp
    (Develop.transport (J).symm.toContinuousLinearMap).contDiff.contDiffAt
  rw [stationary_metric A hm] at hs
  apply hs.congr
  filter_upwards [O.adapted_far A hm he] with z hz using (O.adapted_orbit A hm hz).symm

end Robinson.Restriction

end JSPPenrose.FixedProfileJet.ExhaustionData
