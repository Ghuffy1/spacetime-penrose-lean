module

public import JSPPenrose.SurfaceRiemannTensor
public import JSPPenrose.IntrinsicScalarCurvature

/-!
Ricci and scalar curvature of the actual induced surface metric.
The Gaussian curvature is half its intrinsic scalar curvature.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle
open scoped BigOperators Manifold ContDiff

namespace EmbeddedSurface

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

/-- `Ric(v,w)` is the trace of `u ↦ R(u,w)v`. -/
def surfaceRicciValue (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) (v w : SurfaceTangent x) : ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  MetricContraction.endomorphismTrace (((surface.surfaceRiemannTensor data x).flip w).flip v)

theorem surfaceRicciValue_add_first (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (v v' w : SurfaceTangent x) :
    surface.surfaceRicciValue data x (v + v') w = surface.surfaceRicciValue data x v w + surface.surfaceRicciValue data x v' w := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  simp only [surfaceRicciValue, map_add]

theorem surfaceRicciValue_smul_first (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (c : ℝ) (v w : SurfaceTangent x) :
    surface.surfaceRicciValue data x (c • v) w = c • surface.surfaceRicciValue data x v w := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  simp only [surfaceRicciValue, map_smul]

theorem surfaceRicciValue_add_second (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (v w w' : SurfaceTangent x) :
    surface.surfaceRicciValue data x v (w + w') = surface.surfaceRicciValue data x v w + surface.surfaceRicciValue data x v w' := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change MetricContraction.endomorphismTrace
      (((surface.surfaceRiemannTensor data x).flip (w + w')).flip v) =
    MetricContraction.endomorphismTrace (((surface.surfaceRiemannTensor data x).flip w).flip v) +
      MetricContraction.endomorphismTrace (((surface.surfaceRiemannTensor data x).flip w').flip v)
  have hsum :
      (((surface.surfaceRiemannTensor data x).flip (w + w')).flip v) =
        (((surface.surfaceRiemannTensor data x).flip w).flip v) +
          (((surface.surfaceRiemannTensor data x).flip w').flip v) := by
    apply ContinuousLinearMap.ext
    intro vector
    change surface.surfaceRiemannTensor data x vector (w + w') v =
      surface.surfaceRiemannTensor data x vector w v +
        surface.surfaceRiemannTensor data x vector w' v
    exact congrArg (fun operator : SurfaceTangent x →L[ℝ] SurfaceTangent x => operator v)
      ((surface.surfaceRiemannTensor data x vector).map_add w w')
  rw [hsum, map_add]

theorem surfaceRicciValue_smul_second (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (c : ℝ) (v w : SurfaceTangent x) :
    surface.surfaceRicciValue data x v (c • w) = c • surface.surfaceRicciValue data x v w := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  simp only [surfaceRicciValue, map_smul, ContinuousLinearMap.flip_smul, smul_apply]

def surfaceRicciTensor (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) :
    SurfaceTangent x →L[ℝ] SurfaceTangent x →L[ℝ] ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let bilinear : IsBilinearMap ℝ (surface.surfaceRicciValue data x) := {
    add_left := surface.surfaceRicciValue_add_first data x
    smul_left := surface.surfaceRicciValue_smul_first data x
    add_right := surface.surfaceRicciValue_add_second data x
    smul_right := surface.surfaceRicciValue_smul_second data x
  }
  bilinear.toLinearMap.toContinuousBilinearMap

@[simp] theorem surfaceRicciTensor_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S)
    (v w : SurfaceTangent x) : surface.surfaceRicciTensor data x v w = surface.surfaceRicciValue data x v w := rfl

theorem surfaceRicciValue_eq_sum {ι : Type*} [Fintype ι]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ (basis : OrthonormalBasis ι ℝ (SurfaceTangent x)) (v w : SurfaceTangent x),
      surface.surfaceRicciValue data x v w = ∑ i, surface.inducedMetric data x (basis i)
        (surface.surfaceRiemannTensor data x (basis i) w v) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis v w
  change LinearMap.trace ℝ (SurfaceTangent x) _ = _
  rw [LinearMap.trace_eq_sum_inner _ basis]
  rfl

def surfaceScalarCurvature (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) : ℝ :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  MetricContraction.trace (surface.surfaceRicciTensor data x)

theorem surfaceScalarCurvature_eq_sum {ι : Type*} [Fintype ι]
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (x : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ basis : OrthonormalBasis ι ℝ (SurfaceTangent x),
      surface.surfaceScalarCurvature data x = ∑ j, ∑ i, surface.inducedMetric data x (basis i)
        (surface.surfaceRiemannTensor data x (basis i) (basis j) (basis j)) := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro basis
  rw [surfaceScalarCurvature, MetricContraction.trace_eq_sum _ basis]
  apply Finset.sum_congr rfl
  intro j _
  rw [surfaceRicciTensor_apply, surface.surfaceRicciValue_eq_sum data x basis]

def gaussCurvature (surface : EmbeddedSurface M S) (data : SmoothInitialData M) (point : S) : ℝ :=
  surface.surfaceScalarCurvature data point / 2

@[simp] theorem twice_gaussCurvature (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (point : S) : 2 * surface.gaussCurvature data point = surface.surfaceScalarCurvature data point := by
  unfold gaussCurvature
  ring

end EmbeddedSurface

end

end JSPPenrose
