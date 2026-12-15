import JSPPenrose.OpenSurfacePair

/-! The intrinsic Gauss curvature of a component agrees with that on the whole surface. -/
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

theorem open_surface_gauss (X : Y.UnitNormalField data) (U : Opens S) (z : U)
    (hz : (𝓡∂ 3).IsInteriorPoint (Y.map z.val)) :
    (Y.openRestriction U).gaussCurvature data z = Y.gaussCurvature data z.val := by
  let : RiemannianBundle (SurfaceTangent : S → Type _) :=
    ⟨(Y.inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let : RiemannianBundle (SurfaceTangent : U → Type _) :=
    ⟨((Y.openRestriction U).inducedSmoothRiemannianMetric data).toRiemannianMetric⟩
  let L : SurfaceTangent z.val ≃ₗ[ℝ] SurfaceTangent z :=
    LinearEquiv.refl ℝ (SurfaceTangent z.val)
  have hL (v w : SurfaceTangent z.val) : ⟪L v,L w⟫ = ⟪v,w⟫ := by
    change (Y.openRestriction U).inducedMetric data z v w = Y.inducedMetric data z.val v w
    rw [Y.openRestriction_inducedMetric]
    rfl
  let E := L.isometryOfInner hL
  let B : OrthonormalBasis (Fin 2) ℝ (SurfaceTangent z.val) :=
    (stdOrthonormalBasis ℝ (SurfaceTangent z.val)).reindex
      (finCongr (by change Module.finrank ℝ SurfacePoint = 2; simp [SurfacePoint]))
  have hb (i : Fin 2) : (B.map E) i = B i := by
    rw [OrthonormalBasis.map_apply]
    rfl
  let c := interiorSmoothCoordinateChart (Y.map z.val)
  have hc : Y.map z.val ∈ c.chart.source := mem_interiorSmoothCoordinateChart_source hz
  rw [(X.openRestriction U).gaussCurvature_eq_sectional_plus_secondFundamentalForm
    c (point:=z) hc (B.map E),X.gaussCurvature_eq_sectional_plus_secondFundamentalForm
    c (point:=z.val) hc B]
  simp only [hb,open_surface_form,Y.openRestriction_differential]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
