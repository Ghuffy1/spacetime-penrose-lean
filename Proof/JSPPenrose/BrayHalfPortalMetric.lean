import JSPPenrose.BrayHalfPortal
import JSPPenrose.FlowChartStep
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

local instance BrayHalfPortalMetricMeas : MeasurableSpace M := borel M
local instance BrayHalfPortalMetricBorel : BorelSpace M := ⟨rfl⟩

local notation "I₃" => (𝓡∂ 3)
open JSPPenrose.BrayHalf.Rectangle
variable {a b r R T : ℝ} {c d : SmoothCoordinateChart M}
open FixedProfileJet.Exterior
local notation "E₃" => 𝓘(ℝ, SpatialPoint)
variable {x y z : SpatialPoint} {i j k : Fin 3}

namespace Portal
variable {P : Portal c r} {Q : Portal d R} {F : SpatialPoint → ℝ} {H : SpatialPoint → SpatialPoint}


open Robinson.SmoothFlow

theorem regular_at (hp : p ∈ c.chart.source) (hf : ContMDiff I₃ 𝓘(ℝ,ℝ) ∞ f)
    (he : f =ᶠ[𝓝 p] F ∘ c.chart) (hr : fderiv ℝ F (c.chart p) ≠ 0) :
    mvfderiv (I := I₃) f p ≠ 0 := by
  have ht := c.chart.map_source hp
  have hg : f ∘ c.chart.symm =ᶠ[𝓝 (c.chart p)] F := by
    have hh : f =ᶠ[𝓝 (c.chart.symm (c.chart p))] F ∘ c.chart := by
      rwa [c.chart.left_inv hp]
    filter_upwards [c.chart.open_target.eventually_mem ht,
      (c.chart.continuousAt_symm ht).eventually hh] with y hy hy'
    rw [comp_apply,hy',comp_apply,c.chart.right_inv hy]
  intro hd
  have hd' : mvfderiv (I:=I₃) f (c.chart.symm (c.chart p)) = 0 := by
    rwa [c.chart.left_inv hp]
  have hm := mvfderiv_comp (c.chart p) (hf.mdifferentiable (by simp) _)
    (c.chart_differentiable.mdifferentiableAt_symm ht)
  rw [mvfderiv_eq_fderiv,hd',ContinuousLinearMap.zero_comp,hg.fderiv_eq] at hm
  exact hr hm

theorem form_round (h : c.metricInCoordinates data x = a • (1 : CovariantTensor))
    (v w : SpatialPoint) : form c data x v w = a * ⟪v,w⟫ := by
  rw [form_at,c.metric_pairing_inverseDifferential,h]
  have he : Elliptic.matrixCLM (a • (1 : CovariantTensor)) w = a • w := by
    simp [Elliptic.matrixCLM]
  rw [he,real_inner_smul_right]

theorem agreement (hp : p ∈ c.chart.source) (ht : H (c.chart p) ∈ c.chart.target)
    (hH : ContDiffAt ℝ ∞ H (c.chart p))
    (hz : data.secondFundamentalForm p = 0)
    (h : c.metricInCoordinates data (c.chart p) = a • (1 : CovariantTensor))
    (h' : c.metricInCoordinates data (H (c.chart p)) = b • (1 : CovariantTensor))
    (he : ∀ v w : SpatialPoint, b * ⟪fderiv ℝ H (c.chart p) v, fderiv ℝ H (c.chart p) w⟫ =
      a * ⟪v,w⟫) : FlipAgreement data (move c H) p := by
  refine ⟨hz,fun v w => ?_⟩
  exact (step_metric c data hp ht hH v w).trans
    ((form_round h' _ _).trans ((he _ _).trans
      ((form_round h _ _).symm.trans (push_metric c data hp v w))))

end Portal

end JSPPenrose.FixedProfileJet.ExhaustionData.BrayFold
