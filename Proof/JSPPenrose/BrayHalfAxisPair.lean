import JSPPenrose.BrayHalfAxisModel
noncomputable section
namespace JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
open MeasureTheory Filter Set Metric Function
open scoped Topology ENNReal NNReal RealInnerProductSpace
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold TopologicalSpace
open scoped ContDiff Manifold Matrix.Norms.Elementwise
open OuterAtlas SheetDouble
open JSPPenrose.BrayHalf JSPPenrose.BrayHalf.Diffuse JSPPenrose.BrayHalf.Diffuse.Capacity
open JSPPenrose.BrayHalf.Transport

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {data : SmoothInitialData M} {U V W O K L : Set M} {p : M}
  {s t : Bool} {f g : M → ℝ}

local instance BrayHalfAxisPairMeas : MeasurableSpace M := borel M
local instance BrayHalfAxisPairBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Axis
variable {L₀ : ℝ}


variable (P : Portal c r) (h : Flat data c r) (hT : 6*r < T)

theorem room (hp : p ∈ (wall P h hT i).room) :
    p ∈ chartOuterTail c (2*r) ∧ wallBand (val T i (c.chart p)) :=
  (model P.positive hT i).room P hp

theorem coord (hp : p ∈ (wall P h hT i).room) :
    c.chart ((wall P h hT i).R p) = refl T i (c.chart p) :=
  c.chart.right_inv ((model P.positive hT i).target P (room P h hT hp).2)

theorem next (hp : p ∈ (wall P h hT i).room) :
    (wall P h hT i).R p ∈ chartOuterTail c (2*r) :=
  (model P.positive hT i).next P (room P h hT hp).2

theorem value (hp : p ∈ chartOuterTail c (2*r)) (i : Fin 3) :
    (wall P h hT i).v p = val T i (c.chart p) :=
  P.value_one hp _

theorem holds (hij : i ≠ j) : (wall P h hT i).Holds (wall P h hT j) := by
  intro p hp
  obtain ⟨hs,_⟩ := room P h hT hp
  rw [value P h hT hs,value P h hT (next P h hT hp),coord P h hT hp]
  unfold val
  rw [other hij.symm]

theorem pair (hij : i ≠ j) : (wall P h hT i).Pair (wall P h hT j) := by
  refine ⟨holds P h hT hij,holds P h hT hij.symm,?_⟩
  intro p hp hq
  change c.chart.symm (refl T i (c.chart ((wall P h hT j).R p))) =
    c.chart.symm (refl T j (c.chart ((wall P h hT i).R p)))
  rw [coord P h hT hp,coord P h hT hq,commute hij]


theorem side (i : Fin 3) :
    (wall P h hT i).side = {p | p ∈ c.chart.source → |c.chart p i| < T} := by
  have ht : 0 < T := by linarith only [hT,P.positive]
  ext p
  change |P.value (val T i) p| < 1 ↔ p ∈ c.chart.source → |c.chart p i| < T
  by_cases hp : p ∈ chartOuterTail c (2*r)
  · rw [P.value_one hp,val,abs_div,abs_of_pos ht,div_lt_iff₀ ht,one_mul]
    exact ⟨fun hm _ => hm,fun hm => hm hp.1⟩
  have hh : |P.value (val T i) p| < 1 := by
    by_contra! hn
    have hs : p ∈ chartOuterTail c r := by
      by_contra he
      rw [P.value_zero he,abs_zero] at hn
      norm_num at hn
    exact hp ⟨hs.1,(model P.positive hT i).far _
      (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (hn.trans (P.value_le _ _)))⟩
  refine iff_of_true hh (fun hs => ?_)
  have hl : ‖c.chart p‖ ≤ 2*r := le_of_not_gt fun hn => hp ⟨hs,hn⟩
  have hq : |c.chart p i| ≤ ‖c.chart p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (c.chart p) i
  linarith only [hl,hq,hT,P.positive]

end Axis

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
