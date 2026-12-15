module

public import JSPPenrose.BoundaryManifold

/-!
Metric gradients and normalized gradients for the original initial-data
metric. Regular level sets inherit a unit normal from these fields.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle FiberBundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def gradient (data : SmoothInitialData M) (function : M → ℝ) (point : M) : SpatialTangent point :=
  letI : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  (InnerProductSpace.toDual ℝ (SpatialTangent point)).symm
    (mvfderiv (I := 𝓡∂ 3) function point)

theorem gradient_pairing (data : SmoothInitialData M) (function : M → ℝ)
    (point : M) (vector : SpatialTangent point) :
    data.metric.inner point (data.gradient function point) vector =
      mvfderiv (I := 𝓡∂ 3) function point vector := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  change inner ℝ (data.gradient function point) vector = _
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

theorem gradient_eq_zero_iff (data : SmoothInitialData M) (function : M → ℝ) (point : M) :
    data.gradient function point = 0 ↔ mvfderiv (I := 𝓡∂ 3) function point = 0 := by
  constructor
  · intro hzero
    ext vector
    have hpairing := data.gradient_pairing function point vector
    rw [hzero] at hpairing
    simpa only [map_zero, zero_apply] using hpairing.symm
  · intro hzero
    let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
    unfold gradient
    rw [hzero, map_zero]

theorem gradient_smooth (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (data.gradient function x)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  let : IsManifold (𝓡∂ 3) (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) 2 M)
  let : IsManifold (𝓡∂ 3) ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold (𝓡∂ 3) ∞ M)
  let trivialization := trivializationAt SpatialPoint (SpatialTangent : M → Type _) point
  let basis := (EuclideanSpace.basisFun SpatialIndex ℝ).toBasis
  have hframe := trivialization.isLocalFrameOn_localFrame_baseSet (𝓡∂ 3) ∞ basis
  have hpoint : point ∈ trivialization.baseSet := mem_baseSet_trivializationAt SpatialPoint _ point
  apply data.section_smooth_of_metric_pairings hframe trivialization.open_baseSet hpoint
  intro index
  have hderivative := hfunction.mvfderiv (hframe.contMDiffAt trivialization.open_baseSet hpoint index) (by simp)
  simpa only [data.gradient_pairing] using hderivative

def unitGradient (data : SmoothInitialData M) (function : M → ℝ) (point : M) : SpatialTangent point :=
  (data.tangentNorm point (data.gradient function point))⁻¹ • data.gradient function point

theorem gradient_norm_pos (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    0 < data.tangentNorm point (data.gradient function point) := by
  apply lt_of_le_of_ne (data.tangentNorm_nonneg _ _)
  intro hzero
  exact hregular ((data.gradient_eq_zero_iff function point).mp
    ((data.tangentNorm_eq_zero_iff point _).mp hzero.symm))

theorem unitGradient_pairing (data : SmoothInitialData M) (function : M → ℝ)
    (point : M) (vector : SpatialTangent point) :
    data.metric.inner point (data.unitGradient function point) vector =
      (data.tangentNorm point (data.gradient function point))⁻¹ *
        mvfderiv (I := 𝓡∂ 3) function point vector := by
  simp only [unitGradient, map_smul, smul_apply, smul_eq_mul, data.gradient_pairing]

theorem unitGradient_unit (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    data.metric.inner point (data.unitGradient function point) (data.unitGradient function point) = 1 := by
  have hnorm := (data.gradient_norm_pos hregular).ne'
  simp only [unitGradient, map_smul, smul_apply, smul_eq_mul]
  rw [← data.tangentNorm_sq point (data.gradient function point)]
  field_simp

theorem unitGradient_derivative (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    mvfderiv (I := 𝓡∂ 3) function point (data.unitGradient function point) =
      data.tangentNorm point (data.gradient function point) := by
  have hnorm := (data.gradient_norm_pos hregular).ne'
  rw [unitGradient, map_smul, smul_eq_mul, ← data.gradient_pairing,
    ← data.tangentNorm_sq point (data.gradient function point)]
  field_simp

theorem unitGradient_derivative_pos (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    0 < mvfderiv (I := 𝓡∂ 3) function point (data.unitGradient function point) := by
  rw [data.unitGradient_derivative hregular]
  exact data.gradient_norm_pos hregular

theorem unitGradient_smooth (data : SmoothInitialData M) {function : M → ℝ} {point : M}
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function point)
    (hregular : mvfderiv (I := 𝓡∂ 3) function point ≠ 0) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun x => TotalSpace.mk' SpatialPoint x (data.unitGradient function x)) point := by
  let : RiemannianBundle (SpatialTangent : M → Type _) := ⟨data.metric.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle (𝓡∂ 3) ∞ SpatialPoint (SpatialTangent : M → Type _) :=
    ⟨data.metric.inner, data.metric.contMDiff, fun _ _ _ => rfl⟩
  have hgradient := data.gradient_smooth hfunction
  have hnonzero := (data.gradient_eq_zero_iff function point).not.mpr hregular
  have hsquare := hgradient.inner_bundle hgradient
  have hsqrt : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sqrt
      (data.metric.inner point (data.gradient function point) (data.gradient function point)) :=
    (Real.contDiffAt_sqrt (ne_of_gt (data.metric.pos point _ hnonzero))).contMDiffAt
  have hnorm := hsqrt.comp point hsquare
  exact (hnorm.inv₀ (data.gradient_norm_pos hregular).ne').smul_section hgradient

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S] in
theorem unitGradient_isUnitNormalAt (data : SmoothInitialData M) (surface : EmbeddedSurface M S)
    {function : M → ℝ} (point : S)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function (surface.map point))
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hlevel : ∀ᶠ p in 𝓝 point, function (surface.map p) = function (surface.map point)) :
    surface.IsUnitNormalAt data point (data.unitGradient function (surface.map point)) := by
  refine ⟨data.unitGradient_unit hregular, fun vector => ?_⟩
  rw [data.unitGradient_pairing]
  have hderivative := surface.scalarDerivative_eq_of_eventuallyEq_on_surface point
    (hfunction.mdifferentiableAt (by simp)) mdifferentiableAt_const hlevel vector
  have hzero : mvfderiv (I := 𝓡∂ 3) function (surface.map point)
      (surface.differential point vector) = 0 := by
    simpa [mvfderiv] using hderivative
  rw [hzero, mul_zero]

end

end JSPPenrose.SmoothInitialData
