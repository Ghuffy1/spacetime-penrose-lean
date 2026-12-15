import JSPPenrose.SurfaceOpenSubtypeDerivative
import JSPPenrose.SurfaceExtrinsicRegularity

/-!
An open surface subset carries the actual restricted embedding, induced
metric, normal field and scalar gradient. The identities use the
canonical open-subtype tangent coordinates and the proved identity
inclusion derivative.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set TopologicalSpace Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]

def openRestriction (surface : EmbeddedSurface M S) (domain : Opens S) : EmbeddedSurface M domain where
  map point := surface.map point.val
  smoothEmbedding := ⟨surface.restriction_isImmersion domain,
    surface.smoothEmbedding.isEmbedding.comp Topology.IsEmbedding.subtypeVal⟩

theorem openRestriction_differential (surface : EmbeddedSurface M S) (domain : Opens S)
    (point : domain) :
    (surface.openRestriction domain).differential point = surface.differential point.val := by
  change mfderiv (𝓡 2) (𝓡∂ 3) (surface.map ∘ Subtype.val) point = _
  rw [mfderiv_comp point (surface.smoothEmbedding.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (I := 𝓡 2) (U := domain) (n := ∞)).mdifferentiableAt (by simp)),
    surface_open_subtype_mfderiv]
  exact ContinuousLinearMap.comp_id _

theorem openRestriction_inducedMetric (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (domain : Opens S) (point : domain) :
    (surface.openRestriction domain).inducedMetric data point = surface.inducedMetric data point.val := by
  ext first second
  change data.metric.inner (surface.map point.val)
    ((surface.openRestriction domain).differential point first)
    ((surface.openRestriction domain).differential point second) = _
  rw [surface.openRestriction_differential]
  rfl

namespace UnitNormalField

variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

def openRestriction (normal : surface.UnitNormalField data) (domain : Opens S) :
    (surface.openRestriction domain).UnitNormalField data where
  value point := normal.value point.val
  isUnitNormal point := by
    refine ⟨(normal.isUnitNormal point.val).1, ?_⟩
    intro vector
    change data.metric.inner (surface.map point.val) (normal.value point.val)
      ((surface.openRestriction domain).differential point vector) = 0
    rw [surface.openRestriction_differential]
    exact (normal.isUnitNormal point.val).2 vector
  exists_extension point := ⟨normal.extension point.val, normal.extension_smooth point.val,
    continuous_subtype_val.continuousAt.eventually (normal.extension_agrees point.val)⟩

theorem openRestriction_value (normal : surface.UnitNormalField data) (domain : Opens S)
    (point : domain) : (normal.openRestriction domain).value point = normal.value point.val := rfl

end UnitNormalField

theorem openRestriction_surfaceGradient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (domain : Opens S) (function : S → ℝ) (point : domain)
    (hfunction : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) function point.val) :
    (surface.openRestriction domain).surfaceGradient data (fun other => function other.val) point =
      surface.surfaceGradient data function point.val := by
  have hpairing (vector : SurfaceTangent point.val) :
      surface.inducedMetric data point.val
        ((surface.openRestriction domain).surfaceGradient data (fun other => function other.val) point) vector =
          surface.inducedMetric data point.val (surface.surfaceGradient data function point.val) vector := by
    calc
      surface.inducedMetric data point.val
          ((surface.openRestriction domain).surfaceGradient data (fun other => function other.val) point) vector =
          (surface.openRestriction domain).inducedMetric data point
            ((surface.openRestriction domain).surfaceGradient data (fun other => function other.val) point) vector := by
        rw [surface.openRestriction_inducedMetric]
        rfl
      _ = mvfderiv (I := 𝓡 2) (fun other : domain => function other.val) point vector :=
        (surface.openRestriction domain).surfaceGradient_pairing data _ point vector
      _ = mvfderiv (I := 𝓡 2) function point.val vector := by
        rw [surface_open_subtype_restriction_derivative domain function point hfunction]
        rfl
      _ = surface.inducedMetric data point.val (surface.surfaceGradient data function point.val) vector :=
        (surface.surfaceGradient_pairing data function point.val vector).symm
  let firstGradient : SurfaceTangent point.val :=
    (surface.openRestriction domain).surfaceGradient data (fun other => function other.val) point
  let secondGradient : SurfaceTangent point.val := surface.surfaceGradient data function point.val
  change firstGradient = secondGradient
  by_contra hne
  let difference : SurfaceTangent point.val := firstGradient - secondGradient
  have hnonzero : difference ≠ 0 := sub_ne_zero.mpr hne
  have hpositive := surface.inducedMetric_pos data point.val difference hnonzero
  have hzero : surface.inducedMetric data point.val difference difference = 0 := by
    dsimp only [difference, firstGradient, secondGradient]
    rw [map_sub (surface.inducedMetric data point.val), _root_.sub_apply, hpairing, sub_self]
  rw [hzero] at hpositive
  exact (lt_irrefl (0 : ℝ)) hpositive
end

end JSPPenrose.EmbeddedSurface
