import JSPPenrose.BrayNullRadius

/-! A common radius of adapted charts on any compact set. -/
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

lemma Room.eventually (h : Room α p s) (hs : 0 < s) :
    ∀ᶠ q in 𝓝 p, Room α q (s/2) := by
  obtain ⟨c,hc,hp,ht⟩ := h
  filter_upwards [c.chart.open_source.mem_nhds hp,
    (c.chart.continuousAt hp).eventually (ball_mem_nhds _ (half_pos hs))] with q hq hq'
  refine ⟨c,hc,hq,fun z hz => ht (mem_ball.mpr ?_)⟩
  exact (dist_triangle z (c.chart q) (c.chart p)).trans_lt
    (by simpa only [add_halves] using add_lt_add (mem_ball.mp hz) (show dist (c.chart q) (c.chart p) < s/2 from hq'))

variable (H : Closed e α)
include H

lemma local_room (hp : (Iₓ).IsInteriorPoint p) : ∃ s > 0, Room α p s := by
  let c := interiorSmoothCoordinateChart p
  have hc : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hp
  have hy := c.chart.map_source hc
  obtain ⟨A,hA⟩ := chart_invertible H hy
  have h : ∀ᶠ z in 𝓝 (c.chart p), z ∈ c.chart.target ∧
      ‖inChart α c z - (A : Lin)‖ ≤ slope A := by
    filter_upwards [c.chart.open_target.mem_nhds hy,
      (H.regular c _ hy).continuousAt.eventually
        (ball_mem_nhds _ (slope_pos A))] with z hz hz'
    rw [hA,← dist_eq_norm]
    exact ⟨hz,(mem_ball.mp hz').le⟩
  obtain ⟨s,hs,ht⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,mul_pos (slope_pos A) (half_pos hs),quantitative H hc (half_pos hs) A ?_ ?_⟩
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact fun _ hx => (ht hx).1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact fun _ hx => (ht hx).2

lemma compact_room (hi : ∀ x : X, (Iₓ).IsInteriorPoint x) {K : Set X} (hK : IsCompact K) :
    ∃ r > 0, ∀ p ∈ K, Room α p r := by
  let P (S : Set X) := ∃ r > 0, ∀ p ∈ S, Room α p r
  refine hK.induction_on (p:=P) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,by simp⟩
  · rintro U V hs ⟨r,hr,h⟩
    exact ⟨r,hr,fun p hp => h p (hs hp)⟩
  · rintro U V ⟨r,hr,h⟩ ⟨s,hs,k⟩
    refine ⟨min r s,lt_min hr hs,?_⟩
    rintro p (hp|hp)
    · exact (h p hp).mono (min_le_left _ _)
    exact (k p hp).mono (min_le_right _ _)
  · intro p _
    obtain ⟨s,hs,h⟩ := local_room H (hi p)
    exact ⟨{q | Room α q (s/2)},mem_nhdsWithin_of_mem_nhds (h.eventually hs),
      s/2,half_pos hs,fun _ hq => hq⟩

end NullAtlas

end JSPPenrose.FixedProfileJet.ExhaustionData.Robinson.Twist

