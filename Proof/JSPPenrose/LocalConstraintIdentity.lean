import JSPPenrose.LocalDataGerm
import JSPPenrose.LocalCoordinateMomentum
import JSPPenrose.LocalCoordinateScalarCurvature
import JSPPenrose.CoordinateConstraintLocality
import JSPPenrose.InteriorEllipticChart
import JSPPenrose.InteriorConnectivity

/-! Locality of both constraint densities, with continuity at the original boundary. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000
namespace JSPPenrose.RestCorrection
open MeasureTheory Filter Set Metric Asymptotics
open scoped RealInnerProductSpace Matrix.Norms.Elementwise
open scoped Topology ContDiff ENNReal NNReal

local notation "E" => SpatialPoint
local notation "∂ₑ" => partialDerivative

open scoped Manifold
open AsymptoticEnd

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) (⊤ : ℕ∞) M]
  {data : SmoothInitialData M} {e : AsymptoticEnd M}

open Bundle Manifold
variable {u : M → ℝ} {x : E}

open FiberBundle
variable {D : SmoothInitialData M} {p : M}

theorem SameNear.chart (c : SmoothCoordinateChart M) (hx : x ∈ c.chart.target)
    (h : SameNear data D (c.chart.symm x)) :
    c.metricInCoordinates data =ᶠ[𝓝 x] c.metricInCoordinates D ∧
    c.tensorInCoordinates data =ᶠ[𝓝 x] c.tensorInCoordinates D := by
  have ht := c.chart.symm.continuousAt hx
  constructor
  · filter_upwards [ht.eventually h.metric] with y hy
    unfold SmoothCoordinateChart.metricInCoordinates
    rw [hy]
  · filter_upwards [ht.eventually h.tensor] with y hy
    unfold SmoothCoordinateChart.tensorInCoordinates
    rw [hy]

theorem SameNear.interior_constraints (h : SameNear data D p)
    (hi : (𝓡∂ 3).IsInteriorPoint p) :
    data.intrinsicEnergyDensity p = D.intrinsicEnergyDensity p ∧
    data.intrinsicMomentumNormSq p = D.intrinsicMomentumNormSq p := by
  let c := interiorSmoothCoordinateChart p
  have hp : p ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hi
  have hx := c.chart.map_source hp
  have h' : SameNear data D (c.chart.symm (c.chart p)) := by rwa [c.chart.left_inv hp]
  obtain ⟨hg,hk⟩ := h'.chart c hx
  have he := energyDensity_congr hg hk
  have hm := momentumNormSq_congr hg hk
  rw [← c.intrinsicEnergyDensity_eq_coordinates _ hx,
    ← c.intrinsicEnergyDensity_eq_coordinates _ hx,c.chart.left_inv hp] at he
  rw [← c.intrinsicMomentumNormSq_eq_coordinates _ hx,
    ← c.intrinsicMomentumNormSq_eq_coordinates _ hx,c.chart.left_inv hp] at hm
  exact ⟨he,hm⟩

theorem SameNear.constraints (h : SameNear data D p) :
    data.intrinsicEnergyDensity p = D.intrinsicEnergyDensity p ∧
    data.intrinsicMomentumNormSq p = D.intrinsicMomentumNormSq p := by
  have hc := (isClosed_eq data.intrinsicEnergyDensity_smooth.continuous
    D.intrinsicEnergyDensity_smooth.continuous).inter (isClosed_eq
      data.intrinsicMomentumNormSq_smooth.continuous D.intrinsicMomentumNormSq_smooth.continuous)
  apply hc.mem_of_frequently_of_tendsto _ tendsto_id
  have hf : ∃ᶠ z in 𝓝 p, z ∈ (𝓡∂ 3).interior M :=
    mem_closure_iff_frequently.mp (manifoldInterior_dense p)
  exact (hf.and_eventually h.near).mono fun _ hz => hz.2.interior_constraints hz.1

end JSPPenrose.RestCorrection
