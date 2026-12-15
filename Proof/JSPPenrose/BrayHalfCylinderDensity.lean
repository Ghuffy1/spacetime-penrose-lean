import JSPPenrose.BrayHalfCylinderFactor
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

local instance BrayHalfCylinderDensityMeas : MeasurableSpace M := borel M
local instance BrayHalfCylinderDensityBorel : BorelSpace M := ⟨rfl⟩

variable (A : BrayFold data U) {z : A.Double} {u : A.Double → ℝ}

local instance BrayHalfCylinderDensityDoubleMeas : MeasurableSpace A.Double := borel A.Double
local instance BrayHalfCylinderDensityDoubleBorel : BorelSpace A.Double := ⟨rfl⟩

variable {B : BrayFold data V} {C : BrayFold data W}
local notation "I₃" => (𝓡∂ 3)

open FixedProfileJet.Exterior
variable {c : SmoothCoordinateChart M} {r R T S a : ℝ} {θ : M → ℝ} {x : SpatialPoint} {i : Fin 3}

namespace Cylindrical
variable {A} {t : ℝ}


theorem metric_flat (hg : Axis.Flat data c r) (hx : r < ‖x‖) :
    c.metricInCoordinates data =ᶠ[𝓝 x] fun _ => 1 :=
  (continuous_norm.continuousAt.eventually_const_lt hx).mono fun y hy => hg.metric y hy

theorem scalar_zero (hg : Axis.Flat data c r) (hp : p ∈ chartOuterTail c r) :
    data.scalarCurvature p = 0 := by
  have hh := c.scalarCurvature_eq_coordinates data (c.chart.map_source hp.1)
  rw [c.chart.left_inv hp.1] at hh
  exact hh.trans (flat_scalar (metric_flat hg hp.2))

theorem lap (he : Tail U c r) (hg : Axis.Flat data c r) (hp : p ∈ chartOuterTail c r) :
    data.laplacian (factor c r) p = radialLap (profile r) ‖c.chart p‖ := by
  have ht := c.chart.map_source hp.1
  have hv : factor c r ∘ c.chart.symm =ᶠ[𝓝 (c.chart p)] fun z => profile r ‖z‖ := by
    filter_upwards [c.chart.open_target.eventually_mem ht] with y hy
    rw [comp_apply,factor_at (c.chart.map_target hy),c.chart.right_inv hy]
  have hl := c.laplacian_eq_coordinates data _ (factor_smooth he) ht
  rw [c.chart.left_inv hp.1,coordinateLaplacian_congr_of_eventuallyEq _ hv] at hl
  exact hl.trans (radial_diag (profile_smooth he.positive)
    (he.positive.trans hp.2) (metric_flat hg hp.2))

def backDensity (data : SmoothInitialData M) (c : SmoothCoordinateChart M)
    (r : ℝ) (g : M → ℝ) (p : M) :=
  (factor c r p ^ 2 * speed data g p ^ 2 -
    data.laplacian (factor c r) p * (factor c r p * g p * g p)) +
    data.scalarCurvature p * (factor c r p * g p)^2 / 8

theorem back_core (he : Tail U c r) (hp : p ∉ chartOuterTail c r)
    (data : SmoothInitialData M) (g : M → ℝ) :
    backDensity data c r g p = Capacity.density data g p := by
  rw [backDensity,laplacian_flat data (factor_near he hp),factor_one he.positive hp,Capacity.density]
  ring

theorem back_tail (he : Tail U c r) (hg : Axis.Flat data c r)
    (hp : p ∈ chartOuterTail c r) (g : M → ℝ) :
    backDensity data c r g p =
      profile r ‖c.chart p‖ ^ 2 * speed data g p ^ 2 +
        (-profile r ‖c.chart p‖ * radialLap (profile r) ‖c.chart p‖) * g p ^ 2 := by
  rw [backDensity,lap he hg hp,scalar_zero hg hp,factor_at hp.1]
  ring

theorem front_tail (hg : Axis.Flat data c r)
    (hp : p ∈ chartOuterTail c r) (g : M → ℝ) :
    Capacity.density data g p = speed data g p ^ 2 := by
  rw [Capacity.density,scalar_zero hg hp]
  ring

theorem back_lower (he : Tail U c r) (hg : Axis.Flat data c r)
    (hp : p ∈ chartOuterTail c r) (hb : p ∈ ballSide c (25*r)) (g : M → ℝ) :
    1/10 * speed data g p ^ 2 ≤ backDensity data c r g p := by
  rw [back_tail he hg hp]
  exact le_add_of_le_of_nonneg
    (mul_le_mul_of_nonneg_right (profile_lower he.positive (hb hp.1).le) (sq_nonneg _))
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr (profile_pos he.positive _).le)
      (lap_nonpositive he.positive (he.positive.trans hp.2))) (sq_nonneg _))

theorem back_bound (he : Tail U c r) (hg : Axis.Flat data c r)
    (hp : p ∈ chartOuterTail c (4*r)) (hb : ‖c.chart p‖ ≤ 5*r) (g : M → ℝ) :
    1/10 * speed data g p ^ 2 + 1/(1000*r^2) * g p ^ 2 ≤ backDensity data c r g p := by
  rw [back_tail he hg (tail_mono c (by linarith only [he.positive] : r ≤ 4*r) hp)]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (profile_lower he.positive (by linarith only [he.positive,hb]))
      (sq_nonneg _))
    (mul_le_mul_of_nonneg_right (reserve he.positive hp.2 hb) (sq_nonneg _))

end Cylindrical

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
