import JSPPenrose.BrayHalfAxis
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

local instance BrayHalfAxisModelMeas : MeasurableSpace M := borel M
local instance BrayHalfAxisModelBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Axis
variable {L₀ : ℝ}


theorem smooth (T : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (val T i) := (normal i).contDiff.div_const T

theorem regular (hT : 0 < T) (i : Fin 3) (x : SpatialPoint) :
    fderiv ℝ (val T i) x ≠ 0 := by
  have he : val T i = ⇑(T⁻¹ • normal i) := by
    ext y
    change y i / T = T⁻¹ * y i
    ring
  rw [he,ContinuousLinearMap.fderiv]
  intro h
  have hv := DFunLike.congr_fun h (spatialDirection i)
  change T⁻¹ * (spatialDirection i i) = 0 at hv
  simp [spatialDirection,hT.ne'] at hv


theorem germ (h : wallBand (val T i x)) :
    ∃ v, refl T i =ᶠ[𝓝 x] fun y => linear i y + v := by
  have hc := (smooth T i).continuous.continuousAt (x:=x)
  rcases h.not_zero.lt_or_gt with hx|hx
  · refine ⟨(-2*T) • spatialDirection i,?_⟩
    filter_upwards [hc.eventually_lt_const hx] with y hy
    rw [refl,ite_eq_right (not_lt.mpr hy.le)]
  refine ⟨(2*T) • spatialDirection i,?_⟩
  filter_upwards [hc.eventually_const_lt hx] with y hy
  rw [refl,ite_eq_left hy]

theorem derivative (h : wallBand (val T i x)) :
    fderiv ℝ (refl T i) x = linear i := by
  obtain ⟨v,hv⟩ := germ h
  rw [hv.fderiv_eq]
  exact ((linear i).hasFDerivAt.add_const v).fderiv

theorem local_smooth (h : wallBand (val T i x)) :
    ContDiffAt ℝ ∞ (refl T i) x := by
  obtain ⟨v,hv⟩ := germ h
  exact ((linear i).contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq hv

theorem model (hr : 0 < r) (hT : 6*r < T) (i : Fin 3) :
    Portal.Model r (val T i) (refl T i) := by
  have ht : 0 < T := by linarith
  exact ⟨fun _ _ => (smooth T i).contDiffAt,fun _ hx =>
      lt_of_lt_of_le (by linarith) (width ht hx),
    fun x _ => regular ht _ x,fun x _ => mirror ht _ x,fun _ => fixed ht,
    fun _ => involutive ht,fun _ => local_smooth⟩

structure Flat (data : SmoothInitialData M) (c : SmoothCoordinateChart M) (r : ℝ) : Prop where
  metric : ∀ x, r < ‖x‖ → c.metricInCoordinates data x = 1
  zero : ∀ p ∈ chartOuterTail c r, data.secondFundamentalForm p = 0

variable (P : Portal c r) (h : Flat data c r) (hT : 6*r < T)

include P h hT in
theorem agrees (i : Fin 3) : Portal.Agrees data c (val T i) (refl T i) := by
  intro p hp hx
  have d := model P.positive hT i
  have hy := d.next P hx
  have ht := d.target P hx
  have hb : r < ‖c.chart p‖ := by linarith only [d.far _ hx.1.le,P.positive]
  have hq : r < ‖refl T i (c.chart p)‖ := by
    have h' := hy.2
    change 2*r < ‖c.chart (c.chart.symm (refl T i (c.chart p)))‖ at h'
    rw [c.chart.right_inv ht] at h'
    linarith only [h',P.positive]
  refine Portal.agreement (a:=1) (b:=1) hp ht (local_smooth hx) (h.zero _ ⟨hp,hb⟩)
    (by rw [h.metric _ hb,one_smul]) (by rw [h.metric _ hq,one_smul]) (fun v w => ?_)
  rw [derivative hx,lin_inner]

def wall (i : Fin 3) : Wall data :=
  P.wall (model P.positive hT i) (agrees P h hT i)

end Axis

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
