import JSPPenrose.SchwarzExampleBase
import JSPPenrose.CoordinateScalarCurvature

/-! Euclidean and conformally rescaled tensors on the closed exterior. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace SchwarzExample
open scoped RealInnerProductSpace
local notation "V" => SpatialPoint
local notation "I₃" => 𝓡∂ 3
local notation "δ" => mvfderiv (I:=𝓡∂ 3)

variable {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]

namespace Base
variable (B : Base X) {p : X} {y : V}

theorem onBoundary (p : X) : p ∈ (I₃).boundary X ↔ p ∈ B.C ∧ ‖B.x p‖ = 1 := by
  rw [B.boundary]
  rfl

theorem inside (p : X) : p ∈ B.e.chart.source ↔ p ∈ B.C ∧ 1 < ‖B.x p‖ := by
  rw [B.e.chart_source,B.core,mem_compl_iff,mem_union,B.onBoundary]
  have := B.one_le p
  simp only [mem_compl_iff,not_or,not_not]
  constructor
  · rintro ⟨h,hp⟩
    exact ⟨hp,lt_of_le_of_ne this (fun e => h ⟨hp,e.symm⟩)⟩
  rintro ⟨hp,h⟩
  exact ⟨fun t => h.ne' t.2,hp⟩

theorem inTarget (y : V) : y ∈ B.e.chart.target ↔ 1 < ‖y‖ := by
  rw [B.e.chart_target,B.rad]
  rfl

theorem invX (hy : y ∈ B.e.chart.target) : B.x (B.e.chart.symm y) = y :=
  (B.chart (B.e.chart.map_target hy)).symm.trans (B.e.chart.right_inv hy)

theorem invC (hy : y ∈ B.e.chart.target) : B.e.chart.symm y ∈ B.C :=
  ((B.inside _).mp (B.e.chart.map_target hy)).1

theorem xDerivative (hy : y ∈ B.e.chart.target) (v : V) :
    δ B.x (B.e.chart.symm y) (B.e.inverseDifferential y v) = v := by
  have h : B.x =ᶠ[𝓝 (B.e.chart.symm y)] B.e.chart := by
    filter_upwards [B.e.chart.open_source.mem_nhds (B.e.chart.map_target hy)] with t ht
    exact (B.chart ht).symm
  rw [show δ B.x (B.e.chart.symm y) = mfderiv (𝓡∂ 3) 𝓘(ℝ,V) B.e.chart (B.e.chart.symm y)
    from h.mfderiv_eq]
  exact congrArg (fun f => f v) (B.e.chart_differentiable.comp_symm_deriv hy)

theorem flatCoords (hy : y ∈ B.e.chart.target) :
    B.e.metricInCoordinates B.flat y = 1 := by
  ext i j
  change B.flat.metric.inner (B.e.chart.symm y)
    (B.e.inverseDifferential y (spatialDirection i))
    (B.e.inverseDifferential y (spatialDirection j)) = _
  rw [B.inner _ (B.invC hy),B.xDerivative hy,B.xDerivative hy]
  simp [spatialDirection, EuclideanSpace.inner_single_left, PiLp.single_apply,Matrix.one_apply]

theorem factor (hy : y ∈ B.e.chart.target) : B.u (B.e.chart.symm y) = 1 + ‖y‖⁻¹ := by
  rw [u,B.invX hy]

theorem spatialCoords (hy : y ∈ B.e.chart.target) :
    B.e.metricInCoordinates B.d y = (1 + ‖y‖⁻¹)^4 • (1 : CovariantTensor) := by
  rw [← B.factor hy,← B.flatCoords hy]
  rfl

theorem tensorCoords : B.e.tensorInCoordinates B.d = zeroTensorField := by
  funext z i j
  change B.d.secondFundamentalForm _ _ _ = 0
  rw [B.K]
  rfl

theorem baseTensor : B.e.tensorInCoordinates B.flat = zeroTensorField := by
  funext z i j
  change B.flat.secondFundamentalForm _ _ _ = 0
  rw [B.timeSymmetric]
  rfl

end Base

end SchwarzExample

end JSPPenrose.FixedProfileJet.ExhaustionData
