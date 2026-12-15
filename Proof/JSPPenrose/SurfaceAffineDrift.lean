module

public import JSPPenrose.SurfaceGroundState

/-!
An affine combination of surface drift fields preserves lower bounds
for the ground-state potential. The exact remainder is a nonnegative
multiple of the squared difference of the two fields.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem surfaceDivergence_affine (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (first second : SurfaceVectorField S) (weight : ℝ) (point : S)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (second other)) point) :
    surface.surfaceDivergence data (weight • first + (1 - weight) • second) point =
      weight * surface.surfaceDivergence data first point +
        (1 - weight) * surface.surfaceDivergence data second point := by
  have hfirstDerivative := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.smul_const
    weight (hfirst.mdifferentiableAt (by simp))
  have hsecondDerivative := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.smul_const
    (1 - weight) (hsecond.mdifferentiableAt (by simp))
  have hfirstScaled : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other ((weight • first) other)) point :=
    (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => weight) point from
      contMDiffAt_const).smul_section hfirst
  have hsecondScaled : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (((1 - weight) • second) other)) point :=
    (show ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun _ : S => 1 - weight) point from
      contMDiffAt_const).smul_section hsecond
  have hadd := (surface.surfaceConnection data).isCovariantDerivativeOnUniv.add
    (hfirstScaled.mdifferentiableAt (by simp)) (hsecondScaled.mdifferentiableAt (by simp))
  change LinearMap.trace ℝ (SurfaceTangent point)
    (surface.surfaceConnection data (weight • first + (1 - weight) • second) point).toLinearMap = _
  rw [hadd, hfirstDerivative, hsecondDerivative]
  change LinearMap.trace ℝ (SurfaceTangent point)
    (weight • (surface.surfaceConnection data first point).toLinearMap +
      (1 - weight) • (surface.surfaceConnection data second point).toLinearMap) = _
  rw [map_add, map_smul, map_smul]
  rfl

theorem surface_affine_drift_potential_identity (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ)
    (first second : SurfaceVectorField S) (weight : ℝ) (point : S)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (second other)) point) :
    potential point +
      surface.surfaceDivergence data (weight • first + (1 - weight) • second) point -
      surface.inducedMetric data point
        (weight • first point + (1 - weight) • second point)
        (weight • first point + (1 - weight) • second point) =
    weight * (potential point + surface.surfaceDivergence data first point -
      surface.inducedMetric data point (first point) (first point)) +
    (1 - weight) * (potential point + surface.surfaceDivergence data second point -
      surface.inducedMetric data point (second point) (second point)) +
    weight * (1 - weight) * surface.inducedMetric data point
      (first point - second point) (first point - second point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [surface.surfaceDivergence_affine data first second weight point hfirst hsecond]
  change potential point +
      (weight * surface.surfaceDivergence data first point +
        (1 - weight) * surface.surfaceDivergence data second point) -
      inner ℝ (weight • first point + (1 - weight) • second point)
        (weight • first point + (1 - weight) • second point) =
    weight * (potential point + surface.surfaceDivergence data first point -
      inner ℝ (first point) (first point)) +
    (1 - weight) * (potential point + surface.surfaceDivergence data second point -
      inner ℝ (second point) (second point)) +
    weight * (1 - weight) * inner ℝ
      (first point - second point) (first point - second point)
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, inner_smul_right,
    real_inner_comm (second point) (first point)]
  ring

theorem surface_affine_drift_potential_lower_bound (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ)
    (first second : SurfaceVectorField S) (weight firstBound secondBound : ℝ)
    (hweightNonnegative : 0 ≤ weight) (hweightAtMostOne : weight ≤ 1) (point : S)
    (hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (first other)) point)
    (hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (second other)) point)
    (hfirstBound : firstBound ≤ potential point + surface.surfaceDivergence data first point -
      surface.inducedMetric data point (first point) (first point))
    (hsecondBound : secondBound ≤ potential point + surface.surfaceDivergence data second point -
      surface.inducedMetric data point (second point) (second point)) :
    min firstBound secondBound ≤ potential point +
      surface.surfaceDivergence data (weight • first + (1 - weight) • second) point -
      surface.inducedMetric data point
        (weight • first point + (1 - weight) • second point)
        (weight • first point + (1 - weight) • second point) := by
  letI : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(surface.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  rw [surface.surface_affine_drift_potential_identity data potential first second weight point
    hfirst hsecond]
  have hother : 0 ≤ 1 - weight := sub_nonneg.mpr hweightAtMostOne
  have hnorm : 0 ≤ surface.inducedMetric data point
      (first point - second point) (first point - second point) := by
    by_cases hzero : first point - second point = 0
    · simp only [hzero, map_zero, ContinuousLinearMap.zero_apply, le_refl]
    · exact (surface.inducedMetric_pos data point (first point - second point) hzero).le
  have hremainder := mul_nonneg (mul_nonneg hweightNonnegative hother) hnorm
  have hleft := mul_le_mul_of_nonneg_left
    ((min_le_left firstBound secondBound).trans hfirstBound) hweightNonnegative
  have hright := mul_le_mul_of_nonneg_left
    ((min_le_right firstBound secondBound).trans hsecondBound) hother
  nlinarith only [hleft, hright, hremainder]

end

end JSPPenrose.EmbeddedSurface
