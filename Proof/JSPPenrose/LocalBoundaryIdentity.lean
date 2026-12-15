import JSPPenrose.LocalDataGerm
import JSPPenrose.ConformalBoundaryConditions

/-! Coincidence on an open neighborhood preserves both original boundary expansions. -/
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

theorem SameNear.trace (h : SameNear data D p) :
    data.intrinsicTrace data.secondFundamentalForm p =
      D.intrinsicTrace D.secondFundamentalForm p := by
  let B := Module.finBasis ℝ (SpatialTangent p)
  rw [data.intrinsicTrace_eq_basis _ p B,D.intrinsicTrace_eq_basis _ p B]
  have hb : data.metricInBasis p B = D.metricInBasis p B := by
    unfold SmoothInitialData.metricInBasis
    rw [h.metric.self_of_nhds]
  rw [hb,h.tensor.self_of_nhds]

theorem SameNear.gradient (h : SameNear data D p) (f : M → ℝ) :
    data.gradient f p = D.gradient f p := by
  apply sub_eq_zero.mp
  by_contra he
  have hz (y : SpatialTangent p) :
      D.metric.inner p (data.gradient f p - D.gradient f p) y = 0 := by
    rw [map_sub,sub_apply,D.gradient_pairing,
      ← h.metric.self_of_nhds,data.gradient_pairing,sub_self]
  exact (D.metric.pos p _ he).ne' (hz _)

theorem SameNear.normal {z : BoundaryPoint M} (h : SameNear data D z.val) :
    data.boundaryUnitNormal.value z = D.boundaryUnitNormal.value z := by
  change data.unitGradient (BoundaryPoint.height z) z.val =
    D.unitGradient (BoundaryPoint.height z) z.val
  simp only [SmoothInitialData.unitGradient,SmoothInitialData.tangentNorm,
    h.gradient,h.metric.self_of_nhds]

theorem SameNear.expansion {z : BoundaryPoint M} (h : SameNear data D z.val) (s : HorizonSign) :
    data.boundaryUnitNormal.nullExpansion s z = D.boundaryUnitNormal.nullExpansion s z := by
  let N := data.boundaryUnitNormal.extension z
  have hs : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun y => TotalSpace.mk' SpatialPoint y (N y)) z.val :=
    (data.boundaryUnitNormal.extension_smooth z).mdifferentiableAt (by simp)
  have ha : ∀ᶠ y in 𝓝 z, N y.val = data.boundaryUnitNormal.value y :=
    data.boundaryUnitNormal.extension_agrees z
  have hb : ∀ᶠ y in 𝓝 z, N y.val = D.boundaryUnitNormal.value y := by
    filter_upwards [ha,continuous_subtype_val.continuousAt.eventually h.near] with y hy h'
    exact hy.trans (SameNear.normal (z := y) h')
  rw [data.boundaryUnitNormal.nullExpansion_eq_of_extension s z N hs ha,
    D.boundaryUnitNormal.nullExpansion_eq_of_extension s z N hs hb,
    EmbeddedSurface.nullExpansion_eq,EmbeddedSurface.nullExpansion_eq,
    EmbeddedSurface.meanCurvature_eq,EmbeddedSurface.meanCurvature_eq]
  have hc : data.connection N z.val = D.connection N z.val := h.connection hs
  change LinearMap.trace ℝ (SpatialTangent z.val) (data.connection N z.val).toLinearMap -
      data.metric.inner z.val (N z.val) (data.connection N z.val (N z.val)) +
      s.factor * (data.intrinsicTrace data.secondFundamentalForm z.val -
      data.secondFundamentalForm z.val (N z.val) (N z.val)) = _
  rw [hc,h.trace,h.metric.self_of_nhds,h.tensor.self_of_nhds]
  rfl

end JSPPenrose.RestCorrection
