module

public import JSPPenrose.ConformalMomentum

/-!
The scalar Hessian and Laplacian are constructed from the actual metric
connection. Their field formulas and regularity follow from metric
compatibility and the existing smooth connection.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def hessianTensor (data : SmoothInitialData M) (function : M → ℝ) : IntrinsicTensorField M :=
  fun point => (data.metric.inner point).comp (data.connection (data.gradient function) point)

theorem hessianTensor_apply (data : SmoothInitialData M) (function : M → ℝ) (point : M)
    (direction vector : SpatialTangent point) :
    data.hessianTensor function point direction vector =
      data.metric.inner point (data.connection (data.gradient function) point direction) vector := rfl

def laplacian (data : SmoothInitialData M) (function : M → ℝ) : M → ℝ :=
  data.intrinsicTrace (data.hessianTensor function)

theorem gradient_eq_sum (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ (SpatialTangent point)),
      data.gradient function point =
        ∑ i, mvfderiv (I := 𝓡∂ 3) function point (basis i) • basis i := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  intro ι _ basis
  have hpairing (index) : inner ℝ (basis index) (data.gradient function point) =
      mvfderiv (I := 𝓡∂ 3) function point (basis index) := by
    change data.metric.inner point (basis index) (data.gradient function point) = _
    rw [data.metric.symm, data.gradient_pairing]
  simpa only [hpairing] using (basis.sum_repr' (data.gradient function point)).symm

theorem hessianTensor_apply_of_field (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    {Y : SpatialVectorField M}
    (hY : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3).tangent
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point)
    (direction : SpatialTangent point) :
    data.hessianTensor function point direction (Y point) =
      mvfderiv (I := 𝓡∂ 3) (fun x => mvfderiv (I := 𝓡∂ 3) function x (Y x)) point direction -
        mvfderiv (I := 𝓡∂ 3) function point (data.connection Y point direction) := by
  have hgradient := (data.gradient_smooth hfunction).mdifferentiableAt (by simp)
  have hcompatibility := data.connection_metricDerivative_zero direction hgradient hY
  simp only [tensorDerivativeOnFields, data.gradient_pairing] at hcompatibility
  rw [data.hessianTensor_apply]
  linarith

theorem hessianTensor_apply_eq_extend (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (direction vector : SpatialTangent point) :
    data.hessianTensor function point direction vector =
      mvfderiv (I := 𝓡∂ 3)
          (fun x => mvfderiv (I := 𝓡∂ 3) function x (extend SpatialPoint vector x)) point direction -
        mvfderiv (I := 𝓡∂ 3) function point
          (data.connection (extend SpatialPoint vector) point direction) := by
  simpa only [extend_apply_self] using data.hessianTensor_apply_of_field hfunction
    (mdifferentiableAt_extend (𝓡∂ 3) SpatialPoint vector) direction

theorem hessianTensor_pairing_smooth (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    {X Y : SpatialVectorField M}
    (hX : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (X x)) point)
    (hY : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (Y x)) point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞
      (fun x => data.hessianTensor function x (X x) (Y x)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  exact (data.connection_apply_smooth hX (data.gradient_smooth hfunction)).inner_bundle hY

theorem laplacian_eq_sum (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ (SpatialTangent point)),
      data.laplacian function point = ∑ i, data.hessianTensor function point (basis i) (basis i) := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  intro ι _ basis
  exact data.intrinsicTrace_eq_sum (data.hessianTensor function) point basis

theorem laplacian_smoothAt (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (data.laplacian function) point := by
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply data.intrinsicTrace_smoothAt_of_frame (data.hessianTensor function) hframe
    trivialization.open_baseSet hpoint
  intro i j
  exact data.hessianTensor_pairing_smooth hfunction
    (hframe.contMDiffAt trivialization.open_baseSet hpoint i)
    (hframe.contMDiffAt trivialization.open_baseSet hpoint j)

end

end JSPPenrose.SmoothInitialData
