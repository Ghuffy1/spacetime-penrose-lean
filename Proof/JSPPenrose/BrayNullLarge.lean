import JSPPenrose.BrayNullCompact
import JSPPenrose.HomogeneousNeumannEquation

/-! The end supplies adapted charts containing arbitrarily large balls.
The compact complement then gives a common radius on the entire manifold. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 105000
namespace JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal
open SmoothInitialData SmoothFlow FiberBundle Module ContinuousLinearMap

variable {X : Type*} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
  {x : X} {d : SmoothInitialData X} {R : Potentials d} {V W : SpatialVectorField X}

local notation "δ" => mvfderiv (I := 𝓡∂ 3)
local notation "C∞" => ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞

namespace NullAtlas
open Function
local notation "E" => SpatialPoint
local notation "Iₓ" => (𝓡∂ 3)
local notation "Iₑ" => 𝓘(ℝ,SpatialPoint)
local notation "Lin" => SpatialPoint →L[ℝ] SpatialPoint
variable {e : AsymptoticEnd X} {c b : SmoothCoordinateChart X}
  {α : ∀ x : X, SpatialTangent x →L[ℝ] SpatialPoint}
  {s t r : ℝ} {p q : X} {u v w y z : SpatialPoint}

variable [T2Space X] [ConnectedSpace X] (A : End e d) (H : Closed e α)
include A H

lemma large (hr : 0 < r) : ∀ᶠ p in cocompact X, Room α p r := by
  let c := e.toSmoothCoordinateChart
  let L := ContinuousLinearEquiv.refl ℝ E
  let s := r / slope L
  have hs : 0 < s := div_pos hr (slope_pos L)
  have h : ∀ᶠ z in cocompact E, z ∈ c.chart.target ∧
      ‖inChart α c z - (L : Lin)‖ ≤ slope L := by
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop e.radius,
      H.limit.eventually (ball_mem_nhds _ (slope_pos L))] with z hz hz'
    rw [← dist_eq_norm]
    refine ⟨?_,(mem_ball.mp hz').le⟩
    change z ∈ e.chart.target
    rw [e.chart_target]
    exact hz
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp h
  obtain ⟨R,hR⟩ := hK.isBounded.exists_norm_le
  filter_upwards [End.cover e,A.radius.eventually_gt_atTop (R+2*s)] with p hp hfar
  have hball : ball (c.chart p) (2*s) ⊆ Kᶜ := by
    intro z hz hz'
    have hd := mem_ball.mp hz
    rw [dist_eq_norm] at hd
    change R + 2*s < ‖c.chart p‖ at hfar
    linarith only [hfar,hR _ hz',hd,(abs_le.mp (abs_norm_sub_norm_le z (c.chart p))).1]
  have ht := quantitative H (c:=c) hp hs L
    (fun _ hz => (hout (hball hz)).1) (fun _ hz => (hout (hball hz)).2)
  rwa [show slope L * s = r from mul_div_cancel₀ _ (slope_pos L).ne'] at ht

lemma arbitrarily_large (hr : 0 < r) : ∃ p : X, Room α p r := by
  let : NoncompactSpace X := e.noncompactSpace_of_decay d A.decay
  exact (large A H hr).exists

lemma uniform (hi : ∀ x : X, (Iₓ).IsInteriorPoint x) :
    ∃ r > 0, ∀ p : X, Room α p r := by
  obtain ⟨K,hK,h⟩ := mem_cocompact.mp (large A H zero_lt_one)
  obtain ⟨s,hs,hc⟩ := compact_room H hi hK
  refine ⟨min s 1,lt_min hs zero_lt_one,fun p => ?_⟩
  by_cases hp : p ∈ K
  · exact (hc _ hp).mono (min_le_left _ _)
  exact Room.mono (h hp) (min_le_right _ _)

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

