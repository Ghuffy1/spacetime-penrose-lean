import JSPPenrose.CollarCompactEndpoints
import JSPPenrose.CompactCollarBoundaryMeanCurvature
import JSPPenrose.SurfaceSeamCoefficients
import JSPPenrose.TraceReversedScaling
import JSPPenrose.ConstantTraceExpansion

/-!
The signed compact collar and the original surface have identical
trace-reversed normal rows in the direction from the collar into the
original exterior. The initial coefficient uses the original tangential
trace, while the mixed field uses the original signed mixed covector.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

local instance seamMomentumUnitInterval : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
local instance collarSeamMomentumInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc (0 : ℝ) 1) :=
  ProductCollar.compactHalfSpaceAtlas
local instance collarSeamMomentumInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc (0 : ℝ) 1) :=
  ProductCollar.compactHalfSpace_isManifold

variable (normal : surface.UnitNormalField data) (sign : HorizonSign)
  (first second : S → ℝ) (terminal height length regularizer scale : ℝ)
  (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
  (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
  (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
  (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) (hscale : 0 < scale)

theorem constructedCompactCollar_trace_gap (point : S × Set.Icc (0 : ℝ) 1) :
    let actual := constructedCompactCollarInitialData surface data (normal.signedStabilityDrift sign)
      first second (normal.seamInitialCoefficient sign) terminal height length regularizer scale
      (normal.signedStabilityDrift_smooth sign) hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
      hfirstPositive hsecondPositive hterminal hregularizer hscale
    actual.intrinsicTrace actual.secondFundamentalForm point -
      actual.secondFundamentalForm point
        (ProductCollar.compactNormal (collarLapse first second scale) point)
        (ProductCollar.compactNormal (collarLapse first second scale) point) =
      2 * collarCoefficient (normal.seamInitialCoefficient sign) terminal length (point.1, point.2.val) := by
  exact ProductCollar.compact_tangentialTensorTrace surface data
    (collarLapse first second scale)
    (collarFactor first second (normal.seamInitialCoefficient sign) terminal length scale)
    (collarCoefficient (normal.seamInitialCoefficient sign) terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift (normal.signedStabilityDrift sign))
    (collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive)
    (collarFactor_joint_smooth first second (normal.seamInitialCoefficient sign) terminal length scale
      hfirst hsecond (normal.seamInitialCoefficient_smooth sign) hfirstPositive hsecondPositive)
    (collarCoefficient_joint_smooth (normal.seamInitialCoefficient sign) terminal length
      (normal.seamInitialCoefficient_smooth sign))
    (collarCorrection_joint_smooth terminal height length regularizer hterminal hregularizer)
    (collarDrift_joint_smooth (normal.signedStabilityDrift sign) (normal.signedStabilityDrift_smooth sign))
    (fun point => (collarLapse_positive first second scale hscale point).ne') point

theorem constructedCompactCollar_momentum_row
    (point : S × Set.Icc (0 : ℝ) 1) (htime : point.2.val = 0)
    (coefficient : ℝ) (tangent : SurfaceTangent point.1) :
    let actual := constructedCompactCollarInitialData surface data (normal.signedStabilityDrift sign)
      first second (normal.seamInitialCoefficient sign) terminal height length regularizer scale
      (normal.signedStabilityDrift_smooth sign) hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
      hfirstPositive hsecondPositive hterminal hregularizer hscale
    let seamData := actual.affineSecondFundamental (-sign.factor) 0
    let outward := -ProductCollar.compactNormal (collarLapse first second scale) point
    seamData.traceReversedData.secondFundamentalForm point outward
      (coefficient • outward + ProductCollar.compactLeafVector point tangent) =
      data.traceReversedData.secondFundamentalForm (surface.map point.1) (normal.value point.1)
        (coefficient • normal.value point.1 + surface.differential point.1 tangent) := by
  let actual := constructedCompactCollarInitialData surface data (normal.signedStabilityDrift sign)
    first second (normal.seamInitialCoefficient sign) terminal height length regularizer scale
    (normal.signedStabilityDrift_smooth sign) hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
    hfirstPositive hsecondPositive hterminal hregularizer hscale
  let inward := ProductCollar.compactNormal (collarLapse first second scale) point
  let tangentVector := ProductCollar.compactLeafVector point tangent
  have hunit : actual.metric.inner point inward inward = 1 := by
    rw [constructedCompactCollarInitialData_metric, ProductCollar.inclusion_compactNormal]
    exact ProductCollar.metricForm_normal surface data _ _ _
      (collarLapse_positive first second scale hscale _).ne'
  have horthogonal : actual.metric.inner point inward tangentVector = 0 := by
    rw [constructedCompactCollarInitialData_metric,
      ProductCollar.inclusion_compactNormal, ProductCollar.inclusion_compactLeafVector]
    exact ProductCollar.metricForm_normal_tangent surface data _ _ _ tangent
  have htrace := normal.constructedCompactCollar_trace_gap sign first second terminal height length regularizer scale
    hfirst hsecond hfirstPositive hsecondPositive hterminal hregularizer hscale point
  rw [htime, collarCoefficient_initial] at htrace
  have hnormal := actual.traceReversed_unit_normal_apply (-sign.factor) point inward hunit
  rw [htrace] at hnormal
  have hnormalRow : (actual.affineSecondFundamental (-sign.factor) 0).traceReversedData.secondFundamentalForm
      point (-inward) (-inward) =
      data.traceReversedData.secondFundamentalForm (surface.map point.1)
        (normal.value point.1) (normal.value point.1) := by
    rw [hnormal]
    convert normal.seamInitialCoefficient_normal_row sign point.1 using 1
    ring
  have hmixed := actual.traceReversed_orthogonal_normal_apply (-sign.factor) point inward tangentVector horthogonal
  have hvalue := constructedCompactCollar_tensor_initial_mixed surface data (normal.signedStabilityDrift sign)
    first second (normal.seamInitialCoefficient sign) terminal height length regularizer scale
    (normal.signedStabilityDrift_smooth sign) hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
    hfirstPositive hsecondPositive hterminal hregularizer hscale point htime tangent
  rw [hvalue] at hmixed
  have hmixedRow : (actual.affineSecondFundamental (-sign.factor) 0).traceReversedData.secondFundamentalForm
      point (-inward) tangentVector =
      data.traceReversedData.secondFundamentalForm (surface.map point.1)
        (normal.value point.1) (surface.differential point.1 tangent) := by
    rw [hmixed, neg_neg]
    exact normal.signedStabilityDrift_normal_row sign point.1 tangent
  change (actual.affineSecondFundamental (-sign.factor) 0).traceReversedData.secondFundamentalForm
    point (-inward) (coefficient • (-inward) + tangentVector) = _
  rw [map_add, map_smul, smul_eq_mul, hnormalRow, hmixedRow,
    normal.traceReversed_normal_row]
  rw [normal.traceReversed_normal_normal, normal.traceReversed_normal_tangent]
  ring

theorem constructedCompactCollar_mean_jump (point : S) :
    let actual := constructedCompactCollarInitialData surface data (normal.signedStabilityDrift sign)
      first second (normal.seamInitialCoefficient sign) terminal height length regularizer scale
      (normal.signedStabilityDrift_smooth sign) hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
      hfirstPositive hsecondPositive hterminal hregularizer hscale
    let seamData := actual.affineSecondFundamental (-sign.factor) 0
    let slice := ProductCollar.boundarySliceSurface (S := S) (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
      (Or.inl rfl)
    slice.meanCurvature seamData (-ProductCollar.compactNormal (collarLapse first second scale)) point -
      normal.meanCurvature point = -normal.nullExpansion sign point := by
  let actual := constructedCompactCollarInitialData surface data (normal.signedStabilityDrift sign)
    first second (normal.seamInitialCoefficient sign) terminal height length regularizer scale
    (normal.signedStabilityDrift_smooth sign) hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
    hfirstPositive hsecondPositive hterminal hregularizer hscale
  let time : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let slice := ProductCollar.boundarySliceSurface (S := S) time (Or.inl rfl)
  let lapse := collarLapse first second scale
  have hlapse := collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive
  have hpositive := fun pair => (collarLapse_positive first second scale hscale pair).ne'
  have hmean := ProductCollar.boundarySlice_meanCurvature surface data lapse
    (collarFactor first second (normal.seamInitialCoefficient sign) terminal length scale)
    (collarCoefficient (normal.seamInitialCoefficient sign) terminal length)
    (collarCorrection terminal height length regularizer) (collarDrift (normal.signedStabilityDrift sign))
    hlapse
    (collarFactor_joint_smooth first second (normal.seamInitialCoefficient sign) terminal length scale
      hfirst hsecond (normal.seamInitialCoefficient_smooth sign) hfirstPositive hsecondPositive)
    (collarCoefficient_joint_smooth (normal.seamInitialCoefficient sign) terminal length
      (normal.seamInitialCoefficient_smooth sign))
    (collarCorrection_joint_smooth terminal height length regularizer hterminal hregularizer)
    (collarDrift_joint_smooth (normal.signedStabilityDrift sign) (normal.signedStabilityDrift_smooth sign))
    hpositive time (Or.inl rfl) point (fun other => by
      have h := (collarFactor_time_derivative first second (normal.seamInitialCoefficient sign)
        terminal length scale hfirst hsecond (normal.seamInitialCoefficient_smooth sign)
        hfirstPositive hsecondPositive point other.val).deriv
      simpa only [neg_mul] using h)
  change slice.meanCurvature actual (ProductCollar.compactNormal lapse) point =
    -2 * collarCoefficient (normal.seamInitialCoefficient sign) terminal length (point, 0) at hmean
  rw [collarCoefficient_initial] at hmean
  change slice.meanCurvature (actual.affineSecondFundamental (-sign.factor) 0)
      (-ProductCollar.compactNormal lapse) point - normal.meanCurvature point = _
  rw [slice.meanCurvature_affineSecondFundamental,
    slice.meanCurvature_neg_normal actual (ProductCollar.compactNormal lapse) point
      ((ProductCollar.compactNormal_smooth lapse hlapse hpositive).contMDiffAt.mdifferentiableAt (by simp)),
    hmean]
  convert normal.seam_mean_jump sign point using 1
  ring

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
