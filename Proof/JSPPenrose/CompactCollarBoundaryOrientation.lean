import JSPPenrose.CompactCollarBoundarySlices
import JSPPenrose.BoundaryNormal

/-!
The canonical boundary normal points into the compact collar. It equals
the reciprocal-lapse normal at the left endpoint and its negative at
the right endpoint when the lapse is positive.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem unitGradient_eq_of_positive_pairing (data : SmoothInitialData M)
    (function : M → ℝ) (point : M) (normal : SpatialTangent point)
    (scale : ℝ) (hscale : 0 < scale)
    (hunit : data.metric.inner point normal normal = 1)
    (hpairing : ∀ vector : SpatialTangent point,
      mvfderiv (I := 𝓡∂ 3) function point vector =
        scale * data.metric.inner point normal vector) :
    data.unitGradient function point = normal := by
  let difference := data.gradient function point - scale • normal
  have hdifference (vector : SpatialTangent point) :
      data.metric.inner point difference vector = 0 := by
    change data.metric.inner point (data.gradient function point - scale • normal) vector = 0
    rw [map_sub, sub_apply, data.gradient_pairing, map_smul, smul_apply, smul_eq_mul,
      hpairing, sub_self]
  have hzero : difference = 0 := by
    by_contra hnonzero
    exact (data.metric.pos point difference hnonzero).ne' (hdifference difference)
  have hgradient : data.gradient function point = scale • normal := sub_eq_zero.mp hzero
  have hnorm : data.tangentNorm point (data.gradient function point) = scale := by
    have hsquare := data.tangentNorm_sq point (data.gradient function point)
    simp only [hgradient, map_smul, smul_apply, smul_eq_mul, hunit, mul_one] at hsquare
    apply (sq_eq_sq₀ (data.tangentNorm_nonneg point (data.gradient function point)) hscale.le).mp
    simpa only [hgradient, pow_two] using hsquare
  change (data.tangentNorm point (data.gradient function point))⁻¹ •
    data.gradient function point = normal
  rw [hnorm, hgradient, smul_smul, inv_mul_cancel₀ hscale.ne', one_smul]

end

end JSPPenrose.SmoothInitialData

namespace JSPPenrose.ProductCollar

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]
  {left right : ℝ} [hinterval : Fact (left < right)]

local instance : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc left right) := compactHalfSpaceAtlas
local instance : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc left right) := compactHalfSpace_isManifold

def compactTime (point : S × Set.Icc left right) : ℝ := point.2.val

theorem compactTime_smooth :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (compactTime (S := S) (left := left) (right := right)) :=
  contMDiff_snd.comp rechartedInclusion_smooth

theorem compactTime_derivative (point : S × Set.Icc left right) (vector : SpatialTangent point) :
    mvfderiv (I := 𝓡∂ 3) compactTime point vector =
      (mfderiv (𝓡∂ 3) model rechartedInclusion point vector).2 := by
  have hchain := mvfderiv_comp_apply point mdifferentiableAt_snd
    (rechartedInclusion_smooth.contMDiffAt.mdifferentiableAt (by simp)) vector
  change mvfderiv (I := 𝓡∂ 3) compactTime point vector =
    mfderiv model 𝓘(ℝ, ℝ) (@Prod.snd S ℝ) (rechartedInclusion point)
      (mfderiv (𝓡∂ 3) model rechartedInclusion point vector) at hchain
  rw [mfderiv_snd] at hchain
  exact hchain

theorem compactSlice_isBoundaryPoint (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) (point : S) :
    (𝓡∂ 3).IsBoundaryPoint (point, time) := by
  apply (boundary_iff_chart_zero (point, time) (point, time)
    (mem_chart_source (EuclideanHalfSpace 3) (point, time))).mpr
  change ((chartAt (EuclideanHalfSpace 1) time) time).val 0 = 0
  exact interval_endpoint_chart_zero time htime

def compactBoundaryPoint (time : Set.Icc left right)
    (htime : time.val = left ∨ time.val = right) (point : S) :
    BoundaryPoint (S × Set.Icc left right) :=
  ⟨(point, time), compactSlice_isBoundaryPoint time htime point⟩

theorem compactBoundaryPoint_height_left (time : Set.Icc left right)
    (htime : time.val = left) (point : S) (other : S × Set.Icc left right) :
    BoundaryPoint.height (compactBoundaryPoint time (Or.inl htime) point) other =
      compactTime other - left := by
  change ((chartAt (EuclideanHalfSpace 1) time) other.2).val 0 = other.2.val - left
  rw [Icc_chartedSpaceChartAt_of_le_top (htime.symm ▸ hinterval.out)]
  rfl

theorem compactBoundaryPoint_height_right (time : Set.Icc left right)
    (htime : time.val = right) (point : S) (other : S × Set.Icc left right) :
    BoundaryPoint.height (compactBoundaryPoint time (Or.inr htime) point) other =
      right - compactTime other := by
  change ((chartAt (EuclideanHalfSpace 1) time) other.2).val 0 = right - other.2.val
  rw [Icc_chartedSpaceChartAt_of_top_le htime.ge]
  rfl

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

theorem compactTime_normal_pairing (point : S × Set.Icc left right) (vector : SpatialTangent point) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    mvfderiv (I := 𝓡∂ 3) compactTime point vector =
      (lapse (rechartedInclusion point))⁻¹ *
        actual.metric.inner point (compactNormal lapse point) vector := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  have hmetric := compactInitialData_metric_apply surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive point (compactNormal lapse point) vector
  rw [inclusion_compactNormal, metricForm_apply] at hmetric
  change actual.metric.inner point (compactNormal lapse point) vector =
    lapse (rechartedInclusion point) ^ 2 * (lapse (rechartedInclusion point))⁻¹ *
      (mfderiv (𝓡∂ 3) model rechartedInclusion point vector).2 +
    Real.exp (2 * factor (rechartedInclusion point)) *
      surface.inducedMetric data point.1 0
        (mfderiv (𝓡∂ 3) model rechartedInclusion point vector).1 at hmetric
  simp only [map_zero, zero_apply, mul_zero, add_zero] at hmetric
  change mvfderiv (I := 𝓡∂ 3) compactTime point vector = (lapse (rechartedInclusion point))⁻¹ *
    actual.metric.inner point (compactNormal lapse point) vector
  rw [compactTime_derivative, hmetric]
  field_simp [hpositive (rechartedInclusion point)]

theorem compactBoundaryUnitNormal_left (time : Set.Icc left right)
    (htime : time.val = left) (point : S) (hlapsePoint : 0 < lapse (point, time.val)) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    actual.boundaryUnitNormal.value (compactBoundaryPoint time (Or.inl htime) point) =
      compactNormal lapse (point, time) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let boundary := compactBoundaryPoint time (Or.inl htime) point
  have hheight : BoundaryPoint.height boundary =
      (fun other : S × Set.Icc left right => compactTime other - left) := by
    funext other
    exact compactBoundaryPoint_height_left time htime point other
  have htimeSmooth : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) compactTime (point,time) :=
    compactTime_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hpairing (vector : SpatialTangent (point, time)) :
      mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height boundary) (point, time) vector =
        (lapse (point, time.val))⁻¹ * actual.metric.inner (point, time)
          (compactNormal lapse (point, time)) vector := by
    rw [hheight]
    change (mvfderiv (I := 𝓡∂ 3) (compactTime - fun _ => left) (point, time)) vector = _
    rw [mvfderiv_sub htimeSmooth mdifferentiableAt_const, mvfderiv_const, sub_zero]
    exact compactTime_normal_pairing surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time) vector
  change actual.unitGradient (BoundaryPoint.height boundary) (point, time) = _
  exact actual.unitGradient_eq_of_positive_pairing _ _ _ _ (inv_pos.mpr hlapsePoint)
    (compactNormal_metric_unit surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time)) hpairing

set_option synthInstance.maxHeartbeats 200000 in
theorem compactBoundaryUnitNormal_right (time : Set.Icc left right)
    (htime : time.val = right) (point : S) (hlapsePoint : 0 < lapse (point, time.val)) :
    let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
    actual.boundaryUnitNormal.value (compactBoundaryPoint time (Or.inr htime) point) =
      -compactNormal lapse (point, time) := by
  let actual := compactInitialData (left := left) (right := right) surface data lapse factor coefficient normalCorrection field
    hlapse hfactor hcoefficient hnormalCorrection hfield hpositive
  let boundary := compactBoundaryPoint time (Or.inr htime) point
  have hheight : BoundaryPoint.height boundary =
      (fun other : S × Set.Icc left right => right - compactTime other) := by
    funext other
    exact compactBoundaryPoint_height_right time htime point other
  have htimeSmooth : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) compactTime (point,time) :=
    compactTime_smooth.contMDiffAt.mdifferentiableAt (by simp)
  have hpairing (vector : SpatialTangent (point, time)) :
      mvfderiv (I := 𝓡∂ 3) (BoundaryPoint.height boundary) (point, time) vector =
        (lapse (point, time.val))⁻¹ * actual.metric.inner (point, time)
          (-compactNormal lapse (point, time)) vector := by
    rw [hheight]
    change (mvfderiv (I := 𝓡∂ 3) ((fun _ => right) - compactTime) (point, time)) vector = _
    rw [mvfderiv_sub mdifferentiableAt_const htimeSmooth, mvfderiv_const, zero_sub,
      _root_.neg_apply]
    rw [compactTime_normal_pairing surface data lapse factor coefficient normalCorrection field
      hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time),
      map_neg, neg_apply, mul_neg]
    rfl
  have hunit : actual.metric.inner (point, time)
      (-compactNormal lapse (point, time)) (-compactNormal lapse (point, time)) = 1 := by
    simpa only [map_neg, neg_apply, neg_neg] using
      compactNormal_metric_unit surface data lapse factor coefficient normalCorrection field
        hlapse hfactor hcoefficient hnormalCorrection hfield hpositive (point, time)
  change actual.unitGradient (BoundaryPoint.height boundary) (point, time) = _
  exact actual.unitGradient_eq_of_positive_pairing _ _ _ _ (inv_pos.mpr hlapsePoint) hunit hpairing

end

end JSPPenrose.ProductCollar
