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

local instance BrayHalfAxisPathMeas : MeasurableSpace M := borel M
local instance BrayHalfAxisPathBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Axis
variable {L₀ : ℝ}


def station (x : ℝ) := max (-1:ℝ) (min 1 (2*x-1))

theorem station_continuous : Continuous station := by unfold station; fun_prop

theorem station_bound (x : ℝ) : |station x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def point (T : ℝ) (p : Plane) : SpatialPoint :=
  (T*p.1) • spatialDirection 0 + (T/2) • spatialDirection 1 +
    (T*station p.2) • spatialDirection 2

theorem point_continuous (T : ℝ) : Continuous (point T) := by
  unfold point
  have hs := station_continuous
  fun_prop

theorem first (T : ℝ) (p : Plane) : point T p 0 = T*p.1 := by
  norm_num [point,spatialDirection]

theorem second (T : ℝ) (p : Plane) : point T p 1 = T/2 := by
  norm_num [point,spatialDirection]

theorem third (T : ℝ) (p : Plane) : point T p 2 = T*station p.2 := by
  norm_num [point,spatialDirection]

theorem point_far (hr : 0 < r) (hT : 6*r < T) (p : Plane) : 2*r < ‖point T p‖ := by
  have hh : |point T p 1| ≤ ‖point T p‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (point T p) 1
  rw [second,abs_of_pos (show 0 < T/2 by linarith)] at hh
  linarith

theorem point_flip (hT : 0 < T) (p : Plane) :
    point T (turn p.1,p.2) = refl T 0 (point T p) := by
  ext i
  fin_cases i
  · change point T _ 0 = refl T 0 _ 0
    apply (div_left_inj₀ hT.ne').mp
    change val T 0 _ = val T 0 _
    rw [mirror hT]
    have hv (q : Plane) : val T 0 (point T q) = q.1 := by
      rw [val,first,mul_div_cancel_left₀ _ hT.ne']
    rw [hv,hv]
  · change point T _ 1 = refl T 0 _ 1
    rw [other (by decide : (1 : Fin 3) ≠ 0),second,second]
  change point T _ 2 = refl T 0 _ 2
  rw [other (by decide : (2 : Fin 3) ≠ 0),third,third]

end Axis

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
