import JSPPenrose.ConstantTraceExpansion
import JSPPenrose.RestMixedSearch

/-! Reversing the transverse orientation and converting from the auxiliary second fundamental form on a collar leaf. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace JSPPenrose.FixedProfileJet.ExhaustionData
open Bundle Manifold MeasureTheory Filter Set Metric
open scoped Topology ContDiff Manifold ENNReal NNReal


open AsymptoticEnd Bornology Exterior
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {data : SmoothInitialData M}
    {e : AsymptoticEnd M}

variable {f : M → ℝ} {p : M} {s k : ℝ}

variable {S : Type*} [TopologicalSpace S]
    {c : OpenPartialHomeomorph (ℝ × S) M} {r t : ℝ}
    {σ : HorizonSign} {B : ConnectedComponents (BoundaryPoint M) → HorizonSign}
    {A H : Set M} {μ : ℝ}

variable [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {Y : EmbeddedSurface M S} {N : Y.UnitNormalField (data.traceShift σ k)}

theorem opposite_signed_expansion (U : SpatialVectorField M) (z : S)
    (hu : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (U x)) (Y.map z)) :
    Y.nullExpansion (data.affineSecondFundamental (-σ.factor) 0) σ (-U) z =
      -Y.nullExpansion data .future U z := by
  rw [EmbeddedSurface.nullExpansion, EmbeddedSurface.nullExpansion, nullExpansion_future,
    JSPPenrose.nullExpansion, Y.meanCurvature_affineSecondFundamental,
    Y.meanCurvature_neg_normal data U z hu, Y.tangentialTrace_affineSecondFundamental]
  have he : Y.tangentialTrace data z ((-U) (Y.map z)) =
      Y.tangentialTrace data z (U (Y.map z)) := by
    rw [Y.tangentialTrace_eq, Y.tangentialTrace_eq]
    simp only [Pi.neg_apply, map_neg, neg_apply, neg_neg]
  rw [he]
  cases σ <;> simp [HorizonSign.factor] <;> ring

theorem expansion_eq_mean_if_zero (U : SpatialVectorField M) (z : S)
    (h : data.secondFundamentalForm (Y.map z) = 0) :
    Y.nullExpansion data σ U z = Y.meanCurvature data U z := by
  rw [EmbeddedSurface.nullExpansion, JSPPenrose.nullExpansion]
  have ht : Y.tangentialTrace data z (U (Y.map z)) = 0 := by
    rw [Y.tangentialTrace_eq]
    unfold SmoothInitialData.intrinsicTrace
    simp [h, MetricContraction.trace, MetricContraction.raiseIndex]
  rw [ht, mul_zero, add_zero]

end JSPPenrose.FixedProfileJet.ExhaustionData
