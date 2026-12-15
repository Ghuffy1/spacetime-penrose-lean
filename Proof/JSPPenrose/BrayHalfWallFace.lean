import JSPPenrose.BrayHalfWall
import JSPPenrose.BrayHalfRegularNull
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

local instance BrayHalfWallFaceMeas : MeasurableSpace M := borel M
local instance BrayHalfWallFaceBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}

namespace Wall
variable {A B C : Wall data}


variable (A) (hi : ∀ p : M, (I₃).IsInteriorPoint p) (hs : A.side.Nonempty)

theorem regular_shift (hp : |A.v p| = 1) (a : ℝ) :
    mvfderiv (I := I₃) (fun x => A.v x - a) p ≠ 0 := by
  rw [mvfderiv_fun_sub (A.smooth.mdifferentiable (by simp) p)
    mdifferentiableAt_const,mvfderiv_const,sub_zero]
  exact A.regular _ hp

theorem local_front (hp : p ∈ frontier A.side) :
    ∀ᶠ y in 𝓝 p, y ∈ frontier A.side → A.v y = A.v p := by
  have hh := A.front_subset hp
  filter_upwards [(A.smooth.continuous.tendsto p).eventually
    (Metric.ball_mem_nhds (A.v p) zero_lt_one)] with y hy hy'
  rw [Real.dist_eq,abs_lt] at hy
  have hw := A.front_subset hy'
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hh with h|h <;>
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hw with he|he <;> linarith

include hi in
theorem null [T2Space M] [SigmaCompactSpace M] : data.volume (frontier A.side) = 0 := by
  apply hypersurface_null data hi
  intro p hp
  refine ⟨fun x => A.v x - A.v p,A.smooth.sub contMDiff_const,
    A.regular_shift (A.front_subset hp) _,?_⟩
  exact (A.local_front hp).mono fun y hy hy' => sub_eq_zero.mpr (hy hy')

theorem end_face (ha : |a| = 1) :
    (A.fold hi hs).Face (A.face a) (fun x => A.v x-a) := by
  refine ⟨isClosed_eq A.smooth.continuous continuous_const,
    fun x hx => A.face_mem hi (by rw [show A.v x = a from hx,ha]),
    A.smooth.sub contMDiff_const,fun x hx =>
      A.regular_shift (by rw [show A.v x = a from hx,ha]) _,?_,
    fun _ _ => Eventually.of_forall fun _ h => sub_eq_zero.mp h⟩
  intro x hx
  have he : A.v x = a := hx
  have hv : x ∈ A.room := A.front_room (A.face_mem hi (by rw [he,ha]))
  have hc := A.smooth.continuous.continuousAt (x:=x)
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp ha with h|h
  · filter_upwards [A.open_room.eventually_mem hv,
      hc.eventually_const_lt (show 0 < A.v x by linarith)] with y hy hy'
    change A.v (A.R y) - a = -(A.v y-a)
    rw [A.mirror y hy,turn,ite_eq_left hy',h]
    ring
  filter_upwards [A.open_room.eventually_mem hv,
    hc.eventually_lt_const (show A.v x < 0 by linarith)] with y hy hy'
  change A.v (A.R y) - a = -(A.v y-a)
  rw [A.mirror y hy,turn,ite_eq_right (not_lt.mpr hy'.le),h]
  ring

theorem respects : (Potential.direct A.smooth).Respects (A.fold hi hs) true := by
  intro x hx
  have hc := A.smooth.continuous.continuousAt (x:=x)
  rcases (wallBand.not_zero hx).lt_or_gt with h|h
  · refine ⟨-2,?_⟩
    filter_upwards [A.open_room.eventually_mem hx,hc.eventually_lt_const h] with y hy hy'
    change A.v (A.R y) = -2 + (-1)*A.v y
    rw [A.mirror y hy,turn,ite_eq_right (not_lt.mpr hy'.le)]
    ring
  refine ⟨2,?_⟩
  filter_upwards [A.open_room.eventually_mem hx,hc.eventually_const_lt h] with y hy hy'
  change A.v (A.R y) = 2 + (-1)*A.v y
  rw [A.mirror y hy,turn,ite_eq_left hy']
  ring

end Wall

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
