import JSPPenrose.SurfaceDirectionalL2
import JSPPenrose.SurfaceBoundedMultiplier
import JSPPenrose.SurfaceGroundState
import JSPPenrose.ClosedGraphVariationalExistence

/-!
The actual surface drift operator has a continuous variational form on
the intrinsic H1 completion. A sufficiently large scalar shift makes
this form uniformly coercive.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SurfaceEnergy

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance surfaceDriftFormInstance0 : MeasurableSpace M := borel M
local instance surfaceDriftFormInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceDriftFormInstance2 : MeasurableSpace S := borel S
local instance surfaceDriftFormInstance3 : BorelSpace S := ⟨rfl⟩

def driftZerothCoefficient (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (field : SurfaceVectorField S) (point : S) : ℝ :=
  potential point + surface.surfaceDivergence data field point - fieldSizeSq surface data field point

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem driftZerothCoefficient_continuous (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    Continuous (driftZerothCoefficient surface data potential field) := by
  have hdivergence : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceDivergence data field) :=
    fun point => surface.surfaceDivergence_smoothAt data hfield.contMDiffAt
  have hsize : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fieldSizeSq surface data field) :=
    fun point => surface.contMDiffAt_inducedMetric_apply data hfield.contMDiffAt hfield.contMDiffAt
  exact (hpotential.add hdivergence.continuous).sub hsize.continuous

namespace H1

def surfacePairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

def driftForm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    H1 surface data →L[ℝ] H1 surface data →L[ℝ] ℝ :=
  dirichletForm surface data +
    (2 : ℝ) • surfacePairing.bilinearComp (directionalMap surface data field hfield) (valueMap surface data) +
    surfacePairing.bilinearComp
      ((coefficientMap surface data (driftZerothCoefficient surface data potential field)
        (driftZerothCoefficient_continuous surface data potential hpotential field hfield)).comp
          (valueMap surface data))
      (valueMap surface data)

def shiftedDriftForm (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) : H1 surface data →L[ℝ] H1 surface data →L[ℝ] ℝ :=
  driftForm surface data potential hpotential field hfield +
    shift • surfacePairing.bilinearComp (valueMap surface data) (valueMap surface data)

theorem driftForm_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (first second : H1 surface data) :
    driftForm surface data potential hpotential field hfield first second =
      dirichletForm surface data first second +
        2 * inner ℝ (directionalMap surface data field hfield first) (valueMap surface data second) +
        inner ℝ (coefficientMap surface data (driftZerothCoefficient surface data potential field)
          (driftZerothCoefficient_continuous surface data potential hpotential field hfield)
            (valueMap surface data first)) (valueMap surface data second) := rfl

theorem shiftedDriftForm_apply (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (shift : ℝ) (first second : H1 surface data) :
    shiftedDriftForm surface data potential hpotential field hfield shift first second =
      driftForm surface data potential hpotential field hfield first second +
        shift * inner ℝ (valueMap surface data first) (valueMap surface data second) := rfl

theorem driftForm_garding (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {fieldBound coefficientBound : ℝ} (hfieldBoundNonneg : 0 ≤ fieldBound)
    (hfieldBound : ∀ point, fieldSizeSq surface data field point ≤ fieldBound ^ 2)
    (hcoefficientBound : ∀ point,
      |driftZerothCoefficient surface data potential field point| ≤ coefficientBound)
    (function : H1 surface data) :
    (1 / 2 : ℝ) * ‖function‖ ^ 2 -
      (1 + coefficientBound + 2 * fieldBound ^ 2) * ‖valueMap surface data function‖ ^ 2 ≤
        driftForm surface data potential hpotential field hfield function function := by
  let derivative := directionalMap surface data field hfield function
  let value := valueMap surface data function
  have hderivative : ‖derivative‖ ≤ fieldBound * ‖function‖ :=
    directionalMap_norm_le surface data field hfield hfieldBoundNonneg hfieldBound function
  have hinner : -fieldBound * ‖function‖ * ‖value‖ ≤ inner ℝ derivative value := by
    have habs := abs_real_inner_le_norm derivative value
    have hnorm := mul_le_mul_of_nonneg_right hderivative (norm_nonneg value)
    nlinarith [neg_abs_le (inner ℝ derivative value)]
  have hlower : ∀ point, -coefficientBound ≤ driftZerothCoefficient surface data potential field point :=
    fun point => (abs_le.mp (hcoefficientBound point)).1
  have hcoefficient := coefficientMap_inner_lower surface data
    (driftZerothCoefficient surface data potential field)
    (driftZerothCoefficient_continuous surface data potential hpotential field hfield) hlower value
  rw [driftForm_apply, dirichletForm_self]
  change _ ≤ ‖function‖ ^ 2 - ‖value‖ ^ 2 + 2 * inner ℝ derivative value + _
  nlinarith [sq_nonneg (‖function‖ - 2 * fieldBound * ‖value‖)]

theorem shiftedDriftForm_uniform_coercivity
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    {fieldBound coefficientBound shift : ℝ} (hfieldBoundNonneg : 0 ≤ fieldBound)
    (hfieldBound : ∀ point, fieldSizeSq surface data field point ≤ fieldBound ^ 2)
    (hcoefficientBound : ∀ point,
      |driftZerothCoefficient surface data potential field point| ≤ coefficientBound)
    (hshift : 1 + coefficientBound + 2 * fieldBound ^ 2 ≤ shift)
    (function : H1 surface data) :
    (1 / 2 : ℝ) * ‖function‖ ^ 2 ≤
      shiftedDriftForm surface data potential hpotential field hfield shift function function := by
  have hgarding := driftForm_garding surface data potential hpotential field hfield
    hfieldBoundNonneg hfieldBound hcoefficientBound function
  have hshiftTerm := mul_le_mul_of_nonneg_right hshift (sq_nonneg ‖valueMap surface data function‖)
  rw [shiftedDriftForm_apply, real_inner_self_eq_norm_sq]
  linarith

theorem exists_shiftedDriftForm_coercivity
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold, ∀ function : H1 surface data,
      (1 / 2 : ℝ) * ‖function‖ ^ 2 ≤
        shiftedDriftForm surface data potential hpotential field hfield shift function function := by
  obtain ⟨fieldBound, hfieldBoundNonneg, hfieldBound⟩ :=
    exists_fieldSizeSq_bound surface data field hfield
  obtain ⟨coefficientBound, -, hcoefficientBound⟩ := exists_coefficient_bound
    (driftZerothCoefficient surface data potential field)
    (driftZerothCoefficient_continuous surface data potential hpotential field hfield)
  exact ⟨1 + coefficientBound + 2 * fieldBound ^ 2, fun _ hshift function =>
    shiftedDriftForm_uniform_coercivity surface data potential hpotential field hfield
      hfieldBoundNonneg hfieldBound hcoefficientBound hshift function⟩

theorem exists_shiftedDriftForm_isCoercive
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point))) :
    ∃ threshold : ℝ, ∀ shift ≥ threshold,
      IsCoercive (shiftedDriftForm surface data potential hpotential field hfield shift) := by
  obtain ⟨threshold, hthreshold⟩ :=
    exists_shiftedDriftForm_coercivity surface data potential hpotential field hfield
  refine ⟨threshold, fun shift hshift => ⟨1 / 2, by norm_num, ?_⟩⟩
  intro function
  simpa only [pow_two, mul_assoc] using hthreshold shift hshift function

end H1

end

end JSPPenrose.SurfaceEnergy
