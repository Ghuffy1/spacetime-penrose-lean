import JSPPenrose.SurfaceDriftOperatorPairing

/-!
A constant subtraction from the scalar potential shifts the actual
surface operator and its completed variational form by the same mass term.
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

local instance surfacePotentialShiftInstance0 : MeasurableSpace M := borel M
local instance surfacePotentialShiftInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfacePotentialShiftInstance2 : MeasurableSpace S := borel S
local instance surfacePotentialShiftInstance3 : BorelSpace S := ⟨rfl⟩

omit [T2Space M] in
theorem coefficientMap_sub_const (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (coefficient : S → ℝ) (hcoefficient : Continuous coefficient) (constant : ℝ)
    (value : Lp ℝ 2 (surface.inducedAreaMeasure data)) :
    coefficientMap surface data (fun point => coefficient point - constant)
      (hcoefficient.sub continuous_const) value =
      coefficientMap surface data coefficient hcoefficient value - constant • value := by
  apply Lp.ext
  filter_upwards [coefficientProduct_ae surface data (fun point => coefficient point - constant)
      (hcoefficient.sub continuous_const) value,
    coefficientProduct_ae surface data coefficient hcoefficient value,
    Lp.coeFn_sub (coefficientMap surface data coefficient hcoefficient value) (constant • value),
    Lp.coeFn_smul constant value] with point hshifted horiginal hsub hsmul
  change coefficientProduct surface data (fun point => coefficient point - constant)
    (hcoefficient.sub continuous_const) value point = _
  erw [hshifted, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, horiginal]
  change (coefficient point - constant) * value point =
    coefficient point * value point - constant * value point
  ring

theorem H1.shiftedDriftForm_sub_const (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential : S → ℝ) (hpotential : Continuous potential) (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (constant shift : ℝ) (first second : H1 surface data) :
    H1.shiftedDriftForm surface data (fun point => potential point - constant)
      (hpotential.sub continuous_const) field hfield 0 first second =
      H1.shiftedDriftForm surface data potential hpotential field hfield shift first second -
        (constant + shift) * inner ℝ (H1.valueMap surface data first) (H1.valueMap surface data second) := by
  have hcoefficient : driftZerothCoefficient surface data (fun point => potential point - constant) field =
      (fun point => driftZerothCoefficient surface data potential field point - constant) := by
    funext point
    unfold driftZerothCoefficient
    ring
  have hmultiplier : coefficientMap surface data
      (driftZerothCoefficient surface data (fun point => potential point - constant) field)
      (driftZerothCoefficient_continuous surface data (fun point => potential point - constant)
        (hpotential.sub continuous_const) field hfield) (H1.valueMap surface data first) =
      coefficientMap surface data (driftZerothCoefficient surface data potential field)
        (driftZerothCoefficient_continuous surface data potential hpotential field hfield)
        (H1.valueMap surface data first) - constant • H1.valueMap surface data first := by
    simpa only [hcoefficient] using coefficientMap_sub_const surface data
      (driftZerothCoefficient surface data potential field)
      (driftZerothCoefficient_continuous surface data potential hpotential field hfield)
      constant (H1.valueMap surface data first)
  rw [H1.shiftedDriftForm_apply, H1.shiftedDriftForm_apply,
    H1.driftForm_apply, H1.driftForm_apply, hmultiplier, inner_sub_left, real_inner_smul_left]
  ring

omit [T2Space M] [T2Space S] [CompactSpace S] in
theorem surfaceDriftOperator_sub_const (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential function : S → ℝ) (field : SurfaceVectorField S) (constant : ℝ) (point : S) :
    surface.surfaceDriftOperator data (fun other => potential other - constant) field function point =
      surface.surfaceDriftOperator data potential field function point - constant * function point := by
  unfold EmbeddedSurface.surfaceDriftOperator
  ring

end

end JSPPenrose.SurfaceEnergy
