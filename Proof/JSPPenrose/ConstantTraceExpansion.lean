module

public import JSPPenrose.ConstantTraceInitialData
public import JSPPenrose.SurfaceExpansion

/-!
Tangential trace and null expansion of the signed constant-trace shift.
The expansion identity uses an actual unit normal of the embedded surface.
-/

@[expose] public section

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

@[simp] theorem inducedMetric_affineSecondFundamental (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (a b : ℝ) (point : S) :
    surface.inducedMetric (data.affineSecondFundamental a b) point =
      surface.inducedMetric data point := rfl

@[simp] theorem isUnitNormalAt_affineSecondFundamental (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (a b : ℝ) (point : S)
    (normal : SpatialTangent (surface.map point)) :
    surface.IsUnitNormalAt (data.affineSecondFundamental a b) point normal ↔
      surface.IsUnitNormalAt data point normal := Iff.rfl

@[simp] theorem isUnitNormalField_affineSecondFundamental (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (a b : ℝ) (normal : SpatialVectorField M) :
    surface.IsUnitNormalField (data.affineSecondFundamental a b) normal ↔
      surface.IsUnitNormalField data normal := Iff.rfl

@[simp] theorem meanCurvature_affineSecondFundamental (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (a b : ℝ) (normal : SpatialVectorField M) (point : S) :
    surface.meanCurvature (data.affineSecondFundamental a b) normal point =
      surface.meanCurvature data normal point := rfl

theorem tangentialTrace_affineSecondFundamental (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (a b : ℝ) (point : S)
    (normal : SpatialTangent (surface.map point)) :
    surface.tangentialTrace (data.affineSecondFundamental a b) point normal =
      a * surface.tangentialTrace data point normal +
        b * (3 - data.metric.inner (surface.map point) normal normal) := by
  rw [surface.tangentialTrace_eq, data.affineSecondFundamental_trace,
    data.affineSecondFundamental_apply, surface.tangentialTrace_eq]
  ring

theorem tangentialTrace_traceShift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) (point : S)
    {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    surface.tangentialTrace (data.traceShift sign c) point normal =
      sign.factor * surface.tangentialTrace data point normal - c := by
  rw [SmoothInitialData.traceShift, surface.tangentialTrace_affineSecondFundamental, hnormal.1]
  ring

theorem normalNormal_traceShift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) (point : S)
    {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) :
    (data.traceShift sign c).secondFundamentalForm (surface.map point) normal normal =
      sign.factor * data.secondFundamentalForm (surface.map point) normal normal - c / 2 := by
  rw [data.traceShift_apply, hnormal.1, mul_one]

theorem normalTangent_traceShift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ) (point : S)
    {normal : SpatialTangent (surface.map point)}
    (hnormal : surface.IsUnitNormalAt data point normal) (v : SurfaceTangent point) :
    (data.traceShift sign c).secondFundamentalForm (surface.map point) normal
        (surface.differential point v) =
      sign.factor * data.secondFundamentalForm (surface.map point) normal
        (surface.differential point v) := by
  rw [data.traceShift_apply, hnormal.2 v, mul_zero, sub_zero]

theorem futureExpansion_traceShift (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (sign : HorizonSign) (c : ℝ)
    (normal : SpatialVectorField M) (point : S)
    (hnormal : surface.IsUnitNormalAt data point (normal (surface.map point))) :
    surface.nullExpansion (data.traceShift sign c) .future normal point =
      surface.nullExpansion data sign normal point - c := by
  unfold nullExpansion
  rw [SmoothInitialData.traceShift, surface.meanCurvature_affineSecondFundamental]
  change JSPPenrose.nullExpansion .future (surface.meanCurvature data normal point)
    (surface.tangentialTrace (data.traceShift sign c) point (normal (surface.map point))) = _
  rw [surface.tangentialTrace_traceShift data sign c point hnormal]
  simp only [JSPPenrose.nullExpansion, HorizonSign.factor]
  ring

end

end JSPPenrose.EmbeddedSurface
