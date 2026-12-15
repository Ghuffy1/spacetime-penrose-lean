module

public import JSPPenrose.SurfaceConnection

/-!
Gradient, divergence, Hessian and Laplacian for the actual induced surface
metric, with the product rule and smoothness needed for intrinsic integration.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle FiberBundle Filter Manifold Module Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

def surfaceGradient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (point : S) : SurfaceTangent point :=
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  (InnerProductSpace.toDual ℝ (SurfaceTangent point)).symm
    (mvfderiv (I := 𝓡 2) function point)

theorem surfaceGradient_pairing (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (point : S) (vector : SurfaceTangent point) :
    surface.inducedMetric data point (surface.surfaceGradient data function point) vector =
      mvfderiv (I := 𝓡 2) function point vector := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change inner ℝ (surface.surfaceGradient data function point) vector = _
  unfold surfaceGradient
  exact InnerProductSpace.toDual_symm_apply

theorem surfaceGradient_eq_zero_iff (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : S → ℝ) (point : S) :
    surface.surfaceGradient data function point = 0 ↔
      mvfderiv (I := 𝓡 2) function point = 0 := by
  constructor
  · intro hzero
    ext vector
    have hpairing := surface.surfaceGradient_pairing data function point vector
    rw [hzero] at hpairing
    simpa only [map_zero, zero_apply] using hpairing.symm
  · intro hzero
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    unfold surfaceGradient
    rw [hzero, map_zero]

theorem surfaceGradient_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point) :
    ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (surface.surfaceGradient data function x)) point := by
  letI : IsManifold (𝓡 2) (minSmoothness ℝ 2) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) 2 S)
  letI : IsManifold (𝓡 2) ((∞ : ℕ∞ω) + 1) S := by
    simpa using (inferInstance : IsManifold (𝓡 2) ∞ S)
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SurfacePoint _ point
  apply surface.surfaceSection_smooth_of_metric_pairings data hframe
    trivialization.open_baseSet hpoint
  intro i
  have hderivative := hfunction.mvfderiv
    (hframe.contMDiffAt trivialization.open_baseSet hpoint i) (by simp)
  simpa only [surface.surfaceGradient_pairing] using hderivative

theorem surfaceGradient_add (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {first second : S → ℝ} {point : S}
    (hfirst : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) second point) :
    surface.surfaceGradient data (first + second) point =
      surface.surfaceGradient data first point + surface.surfaceGradient data second point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  unfold surfaceGradient
  rw [mvfderiv_add hfirst hsecond, map_add]

theorem surfaceGradient_mul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {first second : S → ℝ} {point : S}
    (hfirst : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) second point) :
    surface.surfaceGradient data (first * second) point =
      first point • surface.surfaceGradient data second point +
        second point • surface.surfaceGradient data first point := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  unfold surfaceGradient
  rw [mvfderiv_mul hfirst hsecond, map_add, map_smul, map_smul]

def surfaceHessian (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) : SurfaceTensorField S :=
  fun point => (surface.inducedMetric data point).comp
    (surface.surfaceConnection data (surface.surfaceGradient data function) point)

theorem surfaceHessian_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) (point : S) (direction vector : SurfaceTangent point) :
    surface.surfaceHessian data function point direction vector =
      surface.inducedMetric data point
        (surface.surfaceConnection data (surface.surfaceGradient data function) point direction)
        vector := rfl

theorem surfaceHessian_apply_of_field (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    {Y : SurfaceVectorField S}
    (hY : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point)
    (direction : SurfaceTangent point) :
    surface.surfaceHessian data function point direction (Y point) =
      mvfderiv (I := 𝓡 2) (fun x => mvfderiv (I := 𝓡 2) function x (Y x)) point direction -
        mvfderiv (I := 𝓡 2) function point
          (surface.surfaceConnection data Y point direction) := by
  have hgradient := (surface.surfaceGradient_smoothAt data hfunction).mdifferentiableAt (by simp)
  have hcompatibility := surface.surfaceConnection_metricDerivative data direction hgradient hY
  simp only [surface.surfaceGradient_pairing] at hcompatibility
  rw [surface.surfaceHessian_apply]
  linarith

theorem surfaceHessian_pairing_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point)
    {X Y : SurfaceVectorField S}
    (hX : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (X x)) point)
    (hY : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (Y x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞
      (fun x => surface.surfaceHessian data function x (X x) (Y x)) point := by
  exact surface.contMDiffAt_inducedMetric_apply data
    (surface.surfaceConnection_apply_smoothAt data hX
      (surface.surfaceGradient_smoothAt data hfunction)) hY

def surfaceDivergence (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (vectorField : SurfaceVectorField S) (point : S) : ℝ :=
  LinearMap.trace ℝ (SurfaceTangent point)
    (surface.surfaceConnection data vectorField point).toLinearMap

def surfaceLaplacian (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (function : S → ℝ) : S → ℝ :=
  surface.surfaceDivergence data (surface.surfaceGradient data function)

theorem surfaceDivergence_eq_sum (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (vectorField : SurfaceVectorField S) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ (SurfaceTangent point)),
      surface.surfaceDivergence data vectorField point =
        ∑ i, surface.inducedMetric data point
          (surface.surfaceConnection data vectorField point (basis i)) (basis i) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro ι _ basis
  rw [surfaceDivergence, LinearMap.trace_eq_sum_inner _ basis]
  apply Finset.sum_congr rfl
  intro i _
  exact real_inner_comm _ _

theorem surfaceLaplacian_eq_trace_hessian (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : S → ℝ) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    surface.surfaceLaplacian data function point =
      MetricContraction.trace (surface.surfaceHessian data function point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let basis := stdOrthonormalBasis ℝ (SurfaceTangent point)
  calc
    surface.surfaceLaplacian data function point =
        ∑ i, surface.surfaceHessian data function point (basis i) (basis i) :=
      surface.surfaceDivergence_eq_sum data _ point basis
    _ = MetricContraction.trace (surface.surfaceHessian data function point) :=
      (MetricContraction.trace_eq_sum _ basis).symm

theorem surfaceLaplacian_eq_sum (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : S → ℝ) (point : S) :
    letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
      ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
    ∀ {ι : Type*} [Fintype ι] (basis : OrthonormalBasis ι ℝ (SurfaceTangent point)),
      surface.surfaceLaplacian data function point =
        ∑ i, surface.surfaceHessian data function point (basis i) (basis i) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  intro ι _ basis
  exact surface.surfaceDivergence_eq_sum data _ point basis

theorem surfaceDivergence_eq_frameSum (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (vectorField : SurfaceVectorField S)
    {frame : Fin 2 → SurfaceVectorField S} {domain : Set S}
    (hframe : IsLocalFrameOn (𝓡 2) SurfacePoint ∞ frame domain)
    {point : S} (hpoint : point ∈ domain) :
    surface.surfaceDivergence data vectorField point = ∑ i, ∑ j,
      (surface.surfaceFrameGram data frame point)⁻¹ i j *
        surface.inducedMetric data point
          (surface.surfaceConnection data vectorField point (frame i point)) (frame j point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  have hgram : Matrix.gram ℝ (hframe.toBasisAt hpoint) =
      surface.surfaceFrameGram data frame point := by
    ext i j
    simp only [Matrix.gram_apply, IsLocalFrameOn.toBasisAt_coe]
    rfl
  have h := MetricContraction.linearMap_trace_eq_inverse_gram (hframe.toBasisAt hpoint)
    (surface.surfaceConnection data vectorField point).toLinearMap
  have hinner (first second : SurfaceTangent point) :
      inner ℝ first second = surface.inducedMetric data point first second := rfl
  simpa only [surfaceDivergence, hgram, IsLocalFrameOn.toBasisAt_coe,
    hinner, ContinuousLinearMap.coe_coe] using h

theorem surfaceDivergence_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {vectorField : SurfaceVectorField S} {point : S}
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun x => TotalSpace.mk' SurfacePoint x (vectorField x)) point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceDivergence data vectorField) point := by
  let trivialization := trivializationAt SurfacePoint (SurfaceTangent : S → Type _) point
  let basis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡 2) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SurfacePoint _ point
  have hentry (i j : Fin 2) := surface.contMDiffAt_inducedMetric_apply data
    (surface.surfaceConnection_apply_smoothAt data
      (hframe.contMDiffAt trivialization.open_baseSet hpoint i) hfield)
    (hframe.contMDiffAt trivialization.open_baseSet hpoint j)
  have hsum := ContMDiffAt.sum (t := Finset.univ) fun i _ =>
    ContMDiffAt.sum (t := Finset.univ) fun j _ =>
      (surface.surfaceFrameInverseGram_smoothAt data hframe trivialization.open_baseSet hpoint i j).mul
        (hentry i j)
  apply hsum.congr_of_eventuallyEq
  filter_upwards [trivialization.open_baseSet.mem_nhds hpoint] with x hx
  exact surface.surfaceDivergence_eq_frameSum data vectorField hframe hx

theorem surfaceLaplacian_smoothAt (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {function : S → ℝ} {point : S}
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data function) point :=
  surface.surfaceDivergence_smoothAt data (surface.surfaceGradient_smoothAt data hfunction)

theorem surfaceDivergence_smul (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    {function : S → ℝ} {vectorField : SurfaceVectorField S} {point : S}
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point)
    (hfield : MDifferentiableAt (𝓡 2) (𝓡 2).tangent
      (fun x => TotalSpace.mk' SurfacePoint x (vectorField x)) point) :
    surface.surfaceDivergence data (function • vectorField) point =
      function point * surface.surfaceDivergence data vectorField point +
        mvfderiv (I := 𝓡 2) function point (vectorField point) := by
  change LinearMap.trace ℝ (SurfaceTangent point)
    (surface.surfaceConnection data (function • vectorField) point).toLinearMap = _
  rw [(surface.surfaceConnection data).isCovariantDerivativeOnUniv.leibniz hfield hfunction]
  change LinearMap.trace ℝ (SurfaceTangent point)
      (function point • (surface.surfaceConnection data vectorField point).toLinearMap +
        (mvfderiv (I := 𝓡 2) function point).toLinearMap.smulRight (vectorField point)) = _
  simp only [map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul, surfaceDivergence,
    ContinuousLinearMap.coe_coe]

theorem surfaceDivergence_mul_gradient (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) {test function : S → ℝ} {point : S}
    (htest : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) test point)
    (hfunction : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ function point) :
    surface.surfaceDivergence data (test • surface.surfaceGradient data function) point =
      test point * surface.surfaceLaplacian data function point +
        surface.inducedMetric data point (surface.surfaceGradient data test point)
          (surface.surfaceGradient data function point) := by
  simpa only [surfaceLaplacian, surface.surfaceGradient_pairing] using
    surface.surfaceDivergence_smul data htest
      ((surface.surfaceGradient_smoothAt data hfunction).mdifferentiableAt (by simp))

theorem surfaceGradient_energy_nonneg (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (function : S → ℝ) (point : S) :
    0 ≤ surface.inducedMetric data point (surface.surfaceGradient data function point)
      (surface.surfaceGradient data function point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  change 0 ≤ inner ℝ (surface.surfaceGradient data function point)
    (surface.surfaceGradient data function point)
  exact real_inner_self_nonneg

end

end JSPPenrose.EmbeddedSurface
