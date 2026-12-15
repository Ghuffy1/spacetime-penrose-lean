module

public import JSPPenrose.EmbeddedSurface
public import JSPPenrose.HorizonSign

/-!
Mean curvature and null expansions computed from the original Levi-Civita
connection and second fundamental form along an embedded surface.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def IsUnitNormalField (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) : Prop :=
  ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun x => TotalSpace.mk' SpatialPoint x (normal x)) ∧
    ∀ point : S, surface.IsUnitNormalAt data point (normal (surface.map point))

theorem isUnitNormalField_timeReverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) :
    surface.IsUnitNormalField data.timeReverse normal ↔ surface.IsUnitNormalField data normal := Iff.rfl

def meanCurvature (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (point : S) : ℝ :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  MetricContraction.tangentialOperatorTrace (data.connection normal (surface.map point))
    (normal (surface.map point))

theorem meanCurvature_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (point : S) :
    surface.meanCurvature data normal point =
      LinearMap.trace ℝ (SpatialTangent (surface.map point))
        (data.connection normal (surface.map point)).toLinearMap -
      data.metric.inner (surface.map point) (normal (surface.map point))
        (data.connection normal (surface.map point) (normal (surface.map point))) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  exact MetricContraction.tangentialOperatorTrace_eq _ _

theorem meanCurvature_timeReverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (point : S) :
    surface.meanCurvature data.timeReverse normal point = surface.meanCurvature data normal point := rfl

theorem meanCurvature_eq_adapted_sum (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (point : S) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ (basis : OrthonormalBasis SpatialIndex ℝ (SpatialTangent (surface.map point)))
      (normalIndex : SpatialIndex), basis normalIndex = normal (surface.map point) →
      surface.meanCurvature data normal point =
        ∑ i ∈ Finset.univ.erase normalIndex, data.metric.inner (surface.map point)
          (basis i) (data.connection normal (surface.map point) (basis i)) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  intro basis normalIndex hnormal
  unfold meanCurvature
  rw [← hnormal]
  exact MetricContraction.tangentialOperatorTrace_adapted_basis _ _ _

theorem meanCurvature_neg_normal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (normal : SpatialVectorField M) (point : S)
    (hnormal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) (surface.map point)) :
    surface.meanCurvature data (-normal) point = -surface.meanCurvature data normal point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  have hconnection : data.connection (-normal) (surface.map point) =
      -(data.connection normal (surface.map point)) := by
    simpa only [neg_one_smul] using
      data.connection.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hnormal
  unfold meanCurvature
  rw [hconnection]
  change MetricContraction.tangentialOperatorTrace (-(data.connection normal (surface.map point)))
    (-(normal (surface.map point))) = _
  rw [MetricContraction.tangentialOperatorTrace_neg_normal,
    MetricContraction.tangentialOperatorTrace_neg_operator]

def nullExpansion (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (sign : HorizonSign) (normal : SpatialVectorField M) (point : S) : ℝ :=
  JSPPenrose.nullExpansion sign (surface.meanCurvature data normal point)
    (surface.tangentialTrace data point (normal (surface.map point)))

theorem nullExpansion_eq (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (sign : HorizonSign) (normal : SpatialVectorField M) (point : S) :
    surface.nullExpansion data sign normal point = surface.meanCurvature data normal point +
      sign.factor * (data.intrinsicTrace data.secondFundamentalForm (surface.map point) -
        data.secondFundamentalForm (surface.map point) (normal (surface.map point))
          (normal (surface.map point))) := by
  rw [nullExpansion, JSPPenrose.nullExpansion, surface.tangentialTrace_eq]

theorem nullExpansion_timeReverse (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (sign : HorizonSign) (normal : SpatialVectorField M) (point : S) :
    surface.nullExpansion data.timeReverse sign.opposite normal point =
      surface.nullExpansion data sign normal point := by
  unfold nullExpansion
  rw [surface.meanCurvature_timeReverse, surface.tangentialTrace_timeReverse]
  exact JSPPenrose.nullExpansion_timeReversal sign _ _

theorem nullExpansion_neg_normal (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (sign : HorizonSign) (normal : SpatialVectorField M) (point : S)
    (hnormal : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (normal x)) (surface.map point)) :
    surface.nullExpansion data sign.opposite (-normal) point =
      -surface.nullExpansion data sign normal point := by
  unfold nullExpansion
  rw [surface.meanCurvature_neg_normal data normal point hnormal]
  have htrace : surface.tangentialTrace data point ((-normal) (surface.map point)) =
      surface.tangentialTrace data point (normal (surface.map point)) := by
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    exact MetricContraction.tangentialTensorTrace_neg_normal _ _
  rw [htrace]
  cases sign <;> simp [JSPPenrose.nullExpansion, HorizonSign.factor, HorizonSign.opposite] <;> ring

end

end JSPPenrose.EmbeddedSurface
