import JSPPenrose.CompactCollarBoundaryShape
import JSPPenrose.CompactCollarMeanCurvature

/-!
The actual endpoint slice mean curvature and tangential tensor trace.
The shape and trace identities extend through the compact collar and
give zero future null expansion at both endpoint surfaces.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped BigOperators ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance compactCollarBoundaryMeanCurvatureInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance compactCollarBoundaryMeanCurvatureInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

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

theorem boundarySlice_meanCurvature (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) (point : S)
    (hevolution : ∀ t : Set.Icc left right,
      deriv (fun other => factor (point, other)) t.val =
        -lapse (point, t.val) * coefficient (point, t.val)) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    (boundarySliceSurface time htime).meanCurvature actual (compactNormal lapse) point =
      -2 * coefficient (point, time.val) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  have hnormal : (boundarySliceSurface time htime).IsUnitNormalField actual (compactNormal lapse) :=
    ⟨compactNormal_smooth lapse hlapse hpositive, fun other =>
      ⟨compactNormal_metric_unit surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (other, time),
        fun vector => compactNormal_metric_slice surface data lapse factor coefficient normalCorrection field
          hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time other vector⟩⟩
  have hshape (first second : SurfaceTangent point) :
      actual.metric.inner (point, time)
        (actual.connection (compactNormal lapse) (point, time)
          ((boundarySliceSurface time htime).differential point first))
        ((boundarySliceSurface time htime).differential point second) =
      (-coefficient (point, time.val)) * (boundarySliceSurface time htime).inducedMetric
        actual point first second := by
    change compactSliceSecondFundamentalForm surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time) first second = _
    rw [compactSliceSecondFundamentalForm_at_endpoints surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive _ hevolution,
      boundarySlice_inducedMetric surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time htime point]
    ring
  have htrace := (boundarySliceSurface time htime).meanCurvature_eq_twice_umbilic actual
    (compactNormal lapse) point hnormal (-coefficient (point, time.val)) hshape
  simpa only [mul_neg, neg_mul] using htrace

theorem compact_tangentialTensorTrace (point : S × Set.Icc left right) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    actual.intrinsicTrace actual.secondFundamentalForm point -
      actual.secondFundamentalForm point (compactNormal lapse point) (compactNormal lapse point) =
        2 * coefficient (point.1, point.2.val) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let lhs := fun t : Set.Icc left right =>
    actual.intrinsicTrace actual.secondFundamentalForm (point.1, t) -
      actual.secondFundamentalForm (point.1, t) (compactNormal lapse (point.1, t)) (compactNormal lapse (point.1, t))
  let rhs := fun t : Set.Icc left right => 2 * coefficient (point.1, t.val)
  have hlhs : Continuous lhs := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hnormal := (compactNormal_smooth lapse hlapse hpositive) (point.1, t)
    have htrace := actual.intrinsicTrace_smoothAt (x := (point.1,t)) actual.tensor_smooth.contMDiffAt
    have htensor := SmoothInitialData.tensorEvaluation_smoothAt actual.tensor_smooth.contMDiffAt hnormal hnormal
    exact (htrace.sub htensor).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hrhs : Continuous rhs :=
    continuous_const.mul (hcoefficient.continuous.comp (continuous_const.prodMk continuous_subtype_val))
  let interiorTimes : Set (Set.Icc left right) := {t | left < t.val ∧ t.val < right}
  have hclosure : point.2 ∈ closure interiorTimes := by
    rw [closure_subtype]
    have himage : (Subtype.val : Set.Icc left right → ℝ) '' interiorTimes = Ioo left right := by
      ext t
      constructor
      · rintro ⟨value, hvalue, rfl⟩
        exact hvalue
      · intro ht
        exact ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ht, rfl⟩
    rw [himage, closure_Ioo hinterval.out.ne]
    exact point.2.property
  have hsubset : interiorTimes ⊆ {t | lhs t = rhs t} := by
    intro t ht
    have h := interiorSlice_tensorTrace surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive t ht.1 ht.2 point.1
    dsimp only at h
    rw [EmbeddedSurface.tangentialTrace_eq] at h
    change lhs t = rhs t
    exact h
  exact closure_minimal hsubset (isClosed_eq hlhs hrhs) hclosure

theorem boundarySlice_futureExpansion_zero (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) (point : S)
    (hevolution : ∀ t : Set.Icc left right,
      deriv (fun other => factor (point, other)) t.val =
        -lapse (point, t.val) * coefficient (point, t.val)) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    (boundarySliceSurface time htime).nullExpansion actual .future (compactNormal lapse) point = 0 := by
  dsimp only
  rw [EmbeddedSurface.nullExpansion,
    boundarySlice_meanCurvature surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive time htime point hevolution,
    EmbeddedSurface.tangentialTrace_eq]
  erw [compact_tangentialTensorTrace surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time)]
  simp [JSPPenrose.nullExpansion, HorizonSign.factor]

end

end JSPPenrose.ProductCollar
