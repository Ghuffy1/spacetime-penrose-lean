import JSPPenrose.OpenSurfacePair

/-! The surface covariant derivative and divergence computed on an open component. -/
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

open TopologicalSpace EmbeddedSurface
variable {X : Y.UnitNormalField data} {U : Opens S} {z : U}
set_option maxHeartbeats 400000

open FiberBundle

theorem connection_from_extension (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    (V : SurfaceVectorField S) (Z : SpatialVectorField M) (y : S)
    (hy : (𝓡∂ 3).IsInteriorPoint (Y.map y))
    (hV : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞ (fun p => TotalSpace.mk' SurfacePoint p (V p)) y)
    (hZ : ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun p => TotalSpace.mk' SpatialPoint p (Z p))
      (Y.map y))
    (he : ∀ᶠ p in 𝓝 y, Z (Y.map p) = Y.differential p (V p)) (v : SurfaceTangent y) :
    Y.surfaceConnection data V y v =
      Y.tangentAdjoint data y (data.connection Z (Y.map y) (Y.differential y v)) := by
  let W := FiberBundle.extend SurfacePoint v
  have hW : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun p => TotalSpace.mk' SurfacePoint p (W p)) y :=
    contMDiffAt_extend (𝓡 2) SurfacePoint v
  obtain ⟨W',hW',hw⟩ := Y.exists_smooth_tangent_extension y W hW
  have h := Y.surfaceConnection_eq_tangentAdjoint data (interiorSmoothCoordinateChart (Y.map y))
    (point:=y) (mem_interiorSmoothCoordinateChart_source hy) W V W' Z
    (hW.of_le (by simp)) (hV.of_le (by simp)) (hW'.of_le (by simp)) (hZ.of_le (by simp)) hw he
  rwa [hw.self_of_nhds,show W y = v from extend_apply_self _ _] at h

theorem open_surface_divergence (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    (U : Opens S) (V : SurfaceVectorField S) (W : SurfaceVectorField U) (z : U)
    (hz : (𝓡∂ 3).IsInteriorPoint (Y.map z.val))
    (hV : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun p => TotalSpace.mk' SurfacePoint p (V p)) z.val)
    (hW : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun p => TotalSpace.mk' SurfacePoint p (W p)) z)
    (he : ∀ y : U, W y = V y.val) :
    (Y.openRestriction U).surfaceDivergence data W z =
      Y.surfaceDivergence data V z.val := by
  obtain ⟨Z,hZ,h⟩ := Y.exists_smooth_tangent_extension z.val V hV
  have h' : ∀ᶠ y in 𝓝 z, Z ((Y.openRestriction U).map y) =
      (Y.openRestriction U).differential y (W y) := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
    rw [Y.openRestriction_differential,he]
    exact hy
  have heq : ((Y.openRestriction U).surfaceConnection data W z).toLinearMap =
      (Y.surfaceConnection data V z.val).toLinearMap := by
    ext v : 1
    change (Y.openRestriction U).surfaceConnection data W z v = Y.surfaceConnection data V z.val v
    rw [connection_from_extension _ _ W Z z hz hW hZ h' v,
      connection_from_extension _ _ V Z z.val hz hV hZ h v,
      Y.openRestriction_differential,open_surface_adjoint]
    rfl
  unfold surfaceDivergence
  rw [heq]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
