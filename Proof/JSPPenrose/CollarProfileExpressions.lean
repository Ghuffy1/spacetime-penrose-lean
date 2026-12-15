import JSPPenrose.CollarParameterAssembly
import JSPPenrose.ProductCollarConstraintExpressions
import JSPPenrose.ProductCollarTangentialConstraint

/-!
The intrinsic reference-surface collar constraint expressions equal the
concrete profile expressions used in the parameter estimates.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

theorem collar_nullConstraintExpression (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal length scale : ℝ) (point : S × ℝ) :
    ProductCollar.nullConstraintExpression surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (collarDrift field) point =
        collarNullEnergy surface data field first second initial terminal length scale point.2 point.1 := rfl

theorem collar_normalConstraintExpression (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hscale : 0 < scale) (point : S × ℝ) :
    ProductCollar.normalConstraintExpression surface data (collarLapse first second scale)
      (collarFactor first second initial terminal length scale) (collarCoefficient initial terminal length)
      (CollarConstraint.fullCorrection terminal height length regularizer) (collarDrift field) point =
        collarNormalMomentum surface data field first second initial terminal height length regularizer scale point.2 point.1 := by
  let base := logLapseInterpolation first second (CollarConstraint.driftCutoff point.2)
  have hbase : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ base :=
    logLapseInterpolation_contMDiff hfirst hsecond hfirstPositive hsecondPositive _
  have hbasePositive : 0 < base point.1 := logLapseInterpolation_positive first second _ _
  have hdivergence : surface.surfaceDivergence data
      (fun other => collarDrift field (other, point.2)) point.1 =
        CollarConstraint.driftCutoff point.2 * surface.surfaceDivergence data field point.1 := by
    change surface.surfaceDivergence data ((fun _ : S => CollarConstraint.driftCutoff point.2) • field) point.1 = _
    have h := surface.surfaceDivergence_smul data (point := point.1) (function := fun _ : S => CollarConstraint.driftCutoff point.2)
      mdifferentiableAt_const (hfield.mdifferentiableAt (by simp))
    simpa only [mvfderiv_const, zero_apply, add_zero] using h
  have hgradient : surface.surfaceGradient data (fun other => collarLapse first second scale (other, point.2)) point.1 =
      scale • surface.surfaceGradient data base point.1 :=
    surface.surfaceGradient_const_smul data scale base (hbase.mdifferentiableAt (by simp))
  have hpairing : 2 * surface.inducedMetric data point.1 (collarDrift field point)
      (surface.surfaceGradient data (fun other => collarLapse first second scale (other, point.2)) point.1) /
        collarLapse first second scale point =
      2 * surface.inducedMetric data point.1 (collarDrift field point)
        (surface.surfaceLogarithmicGradient data base point.1) := by
    rw [hgradient]
    change 2 * surface.inducedMetric data point.1 (collarDrift field point)
        (scale • surface.surfaceGradient data base point.1) / (scale * base point.1) = _
    simp only [surfaceLogarithmicGradient, map_smul, smul_eq_mul]
    field_simp [hscale.ne', hbasePositive.ne']
  unfold ProductCollar.normalConstraintExpression
  rw [hdivergence, hpairing]
  change Real.exp (-(2 * collarFactor first second initial terminal length scale point)) *
      collarNormalRemainder surface data field first second point.2 point.1 - _ = _
  dsimp only [collarNormalMomentum, collarCoefficient, collarFactor]
  simp only [neg_mul]

theorem collar_tangentialConstraintVector (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal length scale : ℝ) (point : S × ℝ) :
    ProductCollar.tangentialConstraintVector surface data (collarLapse first second scale)
      (collarCoefficient initial terminal length) field CollarConstraint.driftCutoff point =
        collarTangentialMomentumVector surface data field first second initial terminal length scale point.2 point.1 := rfl

theorem collar_tangentialConstraint_normSquare (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal length scale : ℝ) (point : S × ℝ) :
    Real.exp (-(2 * collarFactor first second initial terminal length scale point)) *
      surface.inducedMetric data point.1
        (ProductCollar.tangentialConstraintVector surface data (collarLapse first second scale)
          (collarCoefficient initial terminal length) field CollarConstraint.driftCutoff point)
        (ProductCollar.tangentialConstraintVector surface data (collarLapse first second scale)
          (collarCoefficient initial terminal length) field CollarConstraint.driftCutoff point) =
      (collarTangentialMomentumSize surface data field first second initial terminal length scale point.2 point.1) ^ 2 := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [collar_tangentialConstraintVector]
  let vector := collarTangentialMomentumVector surface data field first second initial terminal length scale point.2 point.1
  have hnonnegative : 0 ≤ surface.inducedMetric data point.1 vector vector := real_inner_self_nonneg (x := vector)
  have hexponential : Real.exp (-(2 * collarFactor first second initial terminal length scale point)) =
      Real.exp (-collarFactor first second initial terminal length scale point) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  dsimp only [collarTangentialMomentumSize]
  rw [mul_pow, Real.sq_sqrt hnonnegative, hexponential]

end

end JSPPenrose.EmbeddedSurface
