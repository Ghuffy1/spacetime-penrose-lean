import JSPPenrose.BrayHalfAxisPair
import JSPPenrose.BrayHalfAxisPath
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

local instance BrayHalfAxisStripMeas : MeasurableSpace M := borel M
local instance BrayHalfAxisStripBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Axis
variable {L₀ : ℝ}


variable (P : Portal c r) (h : Flat data c r) (hT : 6*r < T)

def path (c : SmoothCoordinateChart M) (T : ℝ) : Plane → M :=
  c.chart.symm ∘ point T

include P hT in
theorem point_target (p : Plane) : point T p ∈ c.chart.target :=
  P.target _ (lt_trans (by linarith only [P.positive] : r < 2*r) (point_far P.positive hT p))

include P hT in
theorem path_mem (p : Plane) : path c T p ∈ chartOuterTail c (2*r) := by
  have ht := point_target P hT p
  refine ⟨c.chart.map_target ht,?_⟩
  change 2*r < ‖c.chart (c.chart.symm (point T p))‖
  rw [c.chart.right_inv ht]
  exact point_far P.positive hT p

theorem path_at (i : Fin 3) (p : Plane) :
    (wall P h hT i).v (path c T p) = point T p i / T := by
  rw [value P h hT (path_mem P hT p),val,path,comp_apply,c.chart.right_inv (point_target P hT p)]

theorem path_station (p : Plane) :
    (wall P h hT 2).v (path c T p) = station p.2 := by
  rw [path_at,third,mul_div_cancel_left₀ _ (by linarith only [P.positive,hT] : T ≠ 0)]

def strip : Wall.Strip (wall P h hT 1) (wall P h hT 0) (wall P h hT 2) where
  path := path c T
  continuous := continuous_iff_continuousAt.mpr fun p =>
    (c.chart.continuousAt_symm (point_target P hT p)).comp (point_continuous T).continuousAt
  first := by
    intro p
    have ht : 0 < T := by linarith only [hT,P.positive]
    change |(wall P h hT 1).v _| < 1
    rw [path_at,second,abs_div,abs_of_pos ht,abs_of_pos (half_pos ht),div_lt_iff₀ ht]
    linarith
  second := fun p => by
    rw [path_at,first,mul_div_cancel_left₀ _ (by linarith only [P.positive,hT] : T ≠ 0)]
  third := fun p => by rw [path_station]; exact station_bound _
  bottom := fun x => by rw [path_station]; norm_num [station]
  top := fun x => by rw [path_station]; norm_num [station]
  center := by rw [path_station]; norm_num [station]
  reflect := by
    intro p _
    change c.chart.symm (point T (turn p.1,p.2)) =
      c.chart.symm (refl T 0 (c.chart (c.chart.symm (point T p))))
    rw [c.chart.right_inv (point_target P hT p),point_flip (by linarith only [P.positive,hT] : 0 < T)]

end Axis

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
