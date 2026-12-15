import JSPPenrose.CompactCollarShape
import JSPPenrose.CompactCollarBoundarySlices
import JSPPenrose.IntrinsicRegularity
import Mathlib.Topology.Order.DenselyOrdered

/-!
The actual compact collar second fundamental form extends to both
endpoint slices by smoothness of its defining connection and normal.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Filter Manifold Set FiberBundle
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance compactCollarBoundaryShapeInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarBoundaryShapeInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

def compactLeafLift (field : SurfaceVectorField S) : SpatialVectorField (S × Set.Icc left right) :=
  VectorField.mpullback (𝓡∂ 3) model rechartedInclusion (leafLift field)

omit [IsManifold (𝓡 2) ∞ S] in
theorem compactLeafLift_apply (field : SurfaceVectorField S) (point : S × Set.Icc left right) :
    compactLeafLift field point = compactLeafVector point (field point.1) := rfl

theorem compactLeafLift_smoothAt {field : SurfaceVectorField S} {point : S × Set.Icc left right}
    (hfield : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (field other)) point.1) :
    ContMDiffAt (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun other : S × Set.Icc left right => TotalSpace.mk' SpatialPoint other (compactLeafLift field other)) point := by
  have hnative := leafLift_smoothAt (point := rechartedInclusion point) hfield
  exact hnative.mpullback_vectorField_preimage
    (rechartedInclusion_smooth point) (rechartedInclusion_differential_isInvertible point) (by simp)

variable [CompactSpace S]
  (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
  (lapse factor coefficient normalCorrection : S × ℝ → ℝ)
  (field : (point : S × ℝ) → SurfaceTangent point.1)
  (hlapse : ContMDiff model 𝓘(ℝ, ℝ) ∞ lapse)
  (hfactor : ContMDiff model 𝓘(ℝ, ℝ) ∞ factor)
  (hcoefficient : ContMDiff model 𝓘(ℝ, ℝ) ∞ coefficient)
  (hnormalCorrection : ContMDiff model 𝓘(ℝ, ℝ) ∞ normalCorrection)
  (hfield : ContMDiff model (𝓡 2).tangent ∞
    (fun point => TotalSpace.mk' SurfacePoint point.1 (field point)))
  (hpositive : ∀ point, lapse point ≠ 0)

theorem compactSliceSecondFundamentalForm_at_endpoints (point : S × Set.Icc left right)
    (hevolution : ∀ time : Set.Icc left right,
      deriv (fun other => factor (point.1, other)) time.val =
        -lapse (point.1, time.val) * coefficient (point.1, time.val))
    (first second : SurfaceTangent point.1) :
    compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point first second =
      -coefficient (point.1, point.2.val) * Real.exp (2 * factor (point.1, point.2.val)) *
        surface.inducedMetric data point.1 first second := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let firstField := extend SurfacePoint first
  let secondField := extend SurfacePoint second
  have hfirst : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (firstField other)) point.1 :=
    contMDiffAt_extend (𝓡 2) SurfacePoint first
  have hsecond : ContMDiffAt (𝓡 2) (𝓡 2).tangent ∞
      (fun other => TotalSpace.mk' SurfacePoint other (secondField other)) point.1 :=
    contMDiffAt_extend (𝓡 2) SurfacePoint second
  let leftSide := fun time : Set.Icc left right =>
    actual.metric.inner (point.1, time)
      (actual.connection (compactNormal lapse) (point.1, time) (compactLeafLift firstField (point.1, time)))
      (compactLeafLift secondField (point.1, time))
  let rightSide := fun time : Set.Icc left right =>
    -coefficient (point.1, time.val) * Real.exp (2 * factor (point.1, time.val)) *
      surface.inducedMetric data point.1 first second
  have hleftContinuous : Continuous leftSide := by
    apply continuous_iff_continuousAt.mpr
    intro time
    have hpairing := actual.connection_pairing_smooth
      (compactLeafLift_smoothAt (point := (point.1, time)) hfirst)
      ((compactNormal_smooth lapse hlapse hpositive) (point.1, time))
      (compactLeafLift_smoothAt (point := (point.1, time)) hsecond)
    exact hpairing.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hrightContinuous : Continuous rightSide := by
    have hnative : Continuous (fun t : Set.Icc left right => (point.1,t.val)) :=
      continuous_const.prodMk continuous_subtype_val
    exact ((hcoefficient.continuous.comp hnative).neg.mul
      (Real.continuous_exp.comp (continuous_const.mul (hfactor.continuous.comp hnative)))).mul continuous_const
  let interiorTimes : Set (Set.Icc left right) := {time | left < time.val ∧ time.val < right}
  have hclosure : point.2 ∈ closure interiorTimes := by
    rw [closure_subtype]
    have himage : (Subtype.val : Set.Icc left right → ℝ) '' interiorTimes = Ioo left right := by
      ext time
      constructor
      · rintro ⟨value, hvalue, rfl⟩
        exact hvalue
      · intro htime
        exact ⟨⟨time, ⟨htime.1.le, htime.2.le⟩⟩, htime, rfl⟩
    rw [himage, closure_Ioo hinterval.out.ne]
    exact point.2.property
  have hsubset : interiorTimes ⊆ {time | leftSide time = rightSide time} := by
    intro time htime
    have hshape := compactSliceSecondFundamentalForm_apply surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point.1, time)
      htime.1 htime.2 (hevolution time) first second
    change actual.metric.inner (point.1, time)
      (actual.connection (compactNormal lapse) (point.1, time)
        (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point.1 first))
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice time) point.1 second) = _ at hshape
    simpa only [Set.mem_ofPred_eq, leftSide, rightSide, compactLeafLift_apply, compactSlice_differential,
      firstField, secondField, extend_apply_self] using hshape
  have hequality := closure_minimal hsubset (isClosed_eq hleftContinuous hrightContinuous) hclosure
  change leftSide point.2 = rightSide point.2 at hequality
  change actual.metric.inner point
    (actual.connection (compactNormal lapse) point
      (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1 first))
    (mfderiv (𝓡 2) (𝓡∂ 3) (compactSlice point.2) point.1 second) = _
  simpa only [leftSide, rightSide, compactLeafLift_apply, compactSlice_differential,
    firstField, secondField, extend_apply_self] using hequality

end

end JSPPenrose.ProductCollar
