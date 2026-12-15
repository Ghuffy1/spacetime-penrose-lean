import JSPPenrose.SearchPositiveLapse
import JSPPenrose.SearchSurface
import JSPPenrose.SurfaceConnectionProjection
import JSPPenrose.SurfaceGaussEquation

/-! Adjoints, mixed normal fields and the second fundamental form under open restriction. -/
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

theorem surface_pair_ext {y : S} {v w : SurfaceTangent y}
    (h : ∀ u, Y.inducedMetric data y v u = Y.inducedMetric data y w u) :
    v = w := by
  by_contra hne
  have hp := Y.inducedMetric_pos data y (v-w) (sub_ne_zero.mpr hne)
  rw [map_sub (Y.inducedMetric data y),_root_.sub_apply,h,sub_self] at hp
  exact lt_irrefl _ hp

theorem open_surface_adjoint (Y : EmbeddedSurface M S) (data : SmoothInitialData M)
    (U : Opens S) (z : U) (v : SpatialTangent (Y.map z.val)) :
    (Y.openRestriction U).tangentAdjoint data z v = Y.tangentAdjoint data z.val v := by
  apply surface_pair_ext (Y:=Y) (data:=data) (y:=z.val)
  intro u
  rw [Y.tangentAdjoint_pairing]
  have h := (Y.openRestriction U).tangentAdjoint_pairing data z v u
  rw [Y.openRestriction_inducedMetric,Y.openRestriction_differential] at h
  exact h

theorem open_surface_mixed (X : Y.UnitNormalField data) (U : Opens S) (z : U) :
    (X.openRestriction U).mixedTensorVector z = X.mixedTensorVector z.val := by
  apply surface_pair_ext (Y:=Y) (data:=data) (y:=z.val)
  intro u
  rw [X.mixedTensorVector_pairing]
  have h := (X.openRestriction U).mixedTensorVector_pairing z u
  rw [Y.openRestriction_inducedMetric,Y.openRestriction_differential] at h
  exact h

theorem open_surface_drift (X : Y.UnitNormalField data) (σ : HorizonSign) (U : Opens S) (z : U) :
    (X.openRestriction U).signedStabilityDrift σ z = X.signedStabilityDrift σ z.val := by
  change σ.factor • (X.openRestriction U).mixedTensorVector z = _
  rw [open_surface_mixed]
  rfl

theorem open_surface_form (X : Y.UnitNormalField data) (U : Opens S) (z : U)
    (v w : SurfaceTangent z.val) :
    (X.openRestriction U).secondFundamentalForm z v w = X.secondFundamentalForm z.val v w := by
  rw [(X.openRestriction U).secondFundamentalForm_eq_of_extension z (X.extension z.val)
    ((X.extension_smooth z.val).mdifferentiableAt (by simp))
    (continuous_subtype_val.continuousAt.eventually (X.extension_agrees z.val))]
  rw [Y.openRestriction_differential]
  rfl

end JSPPenrose.FixedProfileJet.ExhaustionData
