import JSPPenrose.SurfaceDriftOperatorPairing
import JSPPenrose.StabilityRellich
import JSPPenrose.CompactVariationalResolvent

/-!
The actual compact surface drift operator has a unique compact
variational resolvent after a sufficiently large scalar shift.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy.H1

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftResolventInstance0 : MeasurableSpace M := borel M
local instance surfaceDriftResolventInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftResolventInstance2 : MeasurableSpace S := borel S
local instance surfaceDriftResolventInstance3 : BorelSpace S := ⟨rfl⟩

theorem exists_compact_drift_resolvent (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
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
            inner ℝ source (valueMap surface data test)) → value = resolvent source) := by
  obtain ⟨threshold, hthreshold⟩ :=
    exists_shiftedDriftForm_isCoercive surface data potential hpotential field hfield
  refine ⟨threshold, fun shift hshift => ?_⟩
  let form := shiftedDriftForm surface data potential hpotential field hfield shift
  have hcoercive : IsCoercive form := hthreshold shift hshift
  let resolvent := ClosedGraphVariational.variationalResolvent form hcoercive (valueMap surface data)
  have hcompact : IsCompactOperator resolvent :=
    ClosedGraphVariational.variationalResolvent_isCompact form hcoercive (valueMap surface data)
      (isCompactOperator_valueMap surface data)
  refine ⟨resolvent, hcompact, hcompact.clm_comp (valueMap surface data), ?_, ?_⟩
  · exact fun source test =>
      ClosedGraphVariational.variationalResolvent_equation form hcoercive (valueMap surface data) source test
  · exact fun source value hequation =>
      ClosedGraphVariational.variationalResolvent_unique form hcoercive (valueMap surface data)
        source value hequation

theorem shifted_drift_equation_of_smooth_solution (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (potential : S → ℝ) (hpotential : Continuous potential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (function : EnergyGenerator surface data)
    (source : Lp ℝ 2 (surface.inducedAreaMeasure data))
    (hequation : ∀ᵐ point ∂surface.inducedAreaMeasure data,
      surface.surfaceDriftOperator data potential field (EnergyGenerator.toSmooth surface data function) point +
        shift * (EnergyGenerator.toSmooth surface data function : S → ℝ) point = source point) :
    ∀ test : H1 surface data,
      shiftedDriftForm surface data potential hpotential field hfield shift
        (function : H1 surface data) test = inner ℝ source (valueMap surface data test) := by
  intro test
  refine UniformSpace.Completion.induction_on test ?_ ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro generator
    rw [shiftedDriftForm_coe_eq_operator, valueMap_coe, JSPPenrose.SurfaceEnergy.surface_real_inner]
    apply integral_congr_ae
    filter_upwards [hequation, EnergyGenerator.valueLp_ae surface data generator]
      with point hsource htest
    rw [hsource, htest]

end

end JSPPenrose.SurfaceEnergy.H1
