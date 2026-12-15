import JSPPenrose.SurfaceDriftPositivePart
import JSPPenrose.SurfaceDriftResolvent

/-!
The actual large-shift drift resolvent is positive and order preserving
on the induced surface L2 space.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy.H1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology ENNReal NNReal RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfacePositiveResolventInstance0 : MeasurableSpace M := borel M
local instance surfacePositiveResolventInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfacePositiveResolventInstance2 : MeasurableSpace S := borel S
local instance surfacePositiveResolventInstance3 : BorelSpace S := ⟨rfl⟩

theorem exists_positive_compact_drift_resolvent
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold,
      ∃ resolvent : Lp ℝ 2 (surface.inducedAreaMeasure data) →L[ℝ] H1 surface data,
        IsCompactOperator resolvent ∧
        IsCompactOperator ((valueMap surface data).comp resolvent) ∧
        (∀ source test,
          shiftedDriftForm surface data potential hpotential field hfield shift (resolvent source) test =
            inner ℝ source (valueMap surface data test)) ∧
        (∀ source value,
          (∀ test, shiftedDriftForm surface data potential hpotential field hfield shift value test =
            inner ℝ source (valueMap surface data test)) → value = resolvent source) ∧
        (∀ source : Lp ℝ 2 (surface.inducedAreaMeasure data),
          (∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ source point) →
          ∀ᵐ point ∂surface.inducedAreaMeasure data, 0 ≤ valueMap surface data (resolvent source) point) ∧
        (∀ first second : Lp ℝ 2 (surface.inducedAreaMeasure data),
          (∀ᵐ point ∂surface.inducedAreaMeasure data, first point ≤ second point) →
          ∀ᵐ point ∂surface.inducedAreaMeasure data,
            valueMap surface data (resolvent first) point ≤ valueMap surface data (resolvent second) point) := by
  obtain ⟨existenceThreshold, hexistence⟩ :=
    exists_compact_drift_resolvent surface data potential hpotential field hfield
  obtain ⟨coerciveThreshold, hcoercive⟩ :=
    exists_shiftedDriftForm_isCoercive surface data potential hpotential field hfield
  refine ⟨max existenceThreshold coerciveThreshold, fun shift hshift => ?_⟩
  obtain ⟨resolvent, hcompact, hcompactValue, hequation, hunique⟩ :=
    hexistence shift ((le_max_left _ _).trans hshift)
  have hform := hcoercive shift ((le_max_right _ _).trans hshift)
  refine ⟨resolvent, hcompact, hcompactValue, hequation, hunique, ?_, ?_⟩
  · intro source hsource
    exact value_nonneg_of_shiftedDrift_weak_solution surface data potential hpotential field hfield
      shift hform source hsource (resolvent source) (hequation source)
  · intro first second hsources
    exact value_le_of_shiftedDrift_weak_solutions surface data potential hpotential field hfield
      shift hform first second hsources (resolvent first) (resolvent second)
      (hequation first) (hequation second)

end

end JSPPenrose.SurfaceEnergy.H1
