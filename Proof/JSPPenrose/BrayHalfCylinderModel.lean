import JSPPenrose.BrayHalfInversionD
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

local instance BrayHalfCylinderModelMeas : MeasurableSpace M := borel M
local instance BrayHalfCylinderModelBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Inversion


theorem inner_refl (hx : x ≠ 0) (v w : SpatialPoint) :
    ⟪v - (2*⟪x,v⟫/‖x‖^2) • x, w - (2*⟪x,w⟫/‖x‖^2) • x⟫ = ⟪v,w⟫ := by
  have hn := norm_pos_iff.mpr hx
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm v x]
  field_simp
  ring

theorem isometric (hT : 0 < T) (hx : x ≠ 0) (a : ℝ) (v w : SpatialPoint) :
    a / ‖refl T x‖^2 * ⟪fderiv ℝ (refl T) x v,fderiv ℝ (refl T) x w⟫ =
      a / ‖x‖^2 * ⟪v,w⟫ := by
  have hn := norm_pos_iff.mpr hx
  rw [norm,derivative T hx,derivative T hx,real_inner_smul_left,real_inner_smul_right,
    inner_refl hx]
  field_simp

theorem model (hr : 0 < r) (hT : 6*r < T) :
    Portal.Model r (val T) (refl T) := by
  have ht : 0 < T := by linarith
  exact ⟨fun _ _ => (smooth ht).contDiffAt,fun _ hx =>
      lt_trans (by linarith) (width ht hx),
    fun _ => regular ht,fun _ => mirror ht,fun _ => fixed ht,fun _ => involutive ht,
    fun _ h => local_smooth (away ht h) T⟩

structure Cylinder (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (r a : ℝ) : Prop where
  metric : ∀ x, r < ‖x‖ → c.metricInCoordinates data x = (a / ‖x‖^2) • (1 : CovariantTensor)
  zero : ∀ p ∈ chartOuterTail c r, data.secondFundamentalForm p = 0

variable (P : Portal c r) (h : Cylinder data c r a) (hT : 6*r < T)

include P h hT in
theorem agrees : Portal.Agrees data c (val T) (refl T) := by
  intro p hp hx
  have d := model P.positive hT
  have hy := d.next P hx
  have ht := d.target P hx
  have hb : r < ‖c.chart p‖ := by linarith only [d.far _ hx.1.le,P.positive]
  have hq : r < ‖refl T (c.chart p)‖ := by
    have h' := hy.2
    change 2*r < ‖c.chart (c.chart.symm (refl T (c.chart p)))‖ at h'
    rw [c.chart.right_inv ht] at h'
    linarith only [h',P.positive]
  have hh : 0 < T := by linarith only [P.positive,hT]
  exact Portal.agreement hp ht (d.reflect _ hx) (h.zero _ ⟨hp,hb⟩)
    (h.metric _ hb) (h.metric _ hq) (isometric hh (away hh hx) a)

def wall : Wall data :=
  P.wall (model P.positive hT) (agrees P h hT)


theorem side :
    (wall P h hT).side = {p | p ∈ c.chart.source → ‖c.chart p‖ < T} := by
  have ht : 0 < T := by linarith only [hT,P.positive]
  ext p
  change |P.value (val T) p| < 1 ↔ p ∈ c.chart.source → ‖c.chart p‖ < T
  by_cases hp : p ∈ chartOuterTail c (2*r)
  · rw [P.value_one hp,lt ht]
    exact ⟨fun hm _ => hm,fun hm => hm hp.1⟩
  have hh : |P.value (val T) p| < 1 := by
    by_contra! hn
    have hs : p ∈ chartOuterTail c r := by
      by_contra he
      rw [P.value_zero he,abs_zero] at hn
      norm_num at hn
    exact hp ⟨hs.1,(model P.positive hT).far _
      (le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (hn.trans (P.value_le _ _)))⟩
  refine iff_of_true hh (fun hs => ?_)
  have hl : ‖c.chart p‖ ≤ 2*r := le_of_not_gt fun hn => hp ⟨hs,hn⟩
  linarith only [hl,hT,P.positive]

end Inversion

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
