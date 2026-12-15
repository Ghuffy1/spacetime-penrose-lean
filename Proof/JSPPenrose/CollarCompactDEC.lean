import JSPPenrose.CollarCompactData
import JSPPenrose.CollarProfileExpressions
import JSPPenrose.CompactCollarPointwiseConstraints
import JSPPenrose.CollarEndpointMargin

/-!
The concrete compact collar data satisfy the same positive energy margin
as their explicitly estimated profiles, including both boundary leaves.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Manifold Set
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S]

local instance collarDECUnitInterval : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩
local instance collarCompactDECInstance0 : ChartedSpace (EuclideanHalfSpace 3) (S × Set.Icc (0 : ℝ) 1) :=
  ProductCollar.compactHalfSpaceAtlas
local instance collarCompactDECInstance1 : IsManifold (𝓡∂ 3) ∞ (S × Set.Icc (0 : ℝ) 1) :=
  ProductCollar.compactHalfSpace_isManifold

theorem constructedCompactCollar_constraint_profiles
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) (hscale : 0 < scale)
    (point : S × Set.Icc (0 : ℝ) 1) (hleft : 0 < point.2.val) (hright : point.2.val < 1) :
    let actual := constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale
    actual.intrinsicEnergyDensity point =
      collarNullEnergy surface data field first second initial terminal length scale point.2.val point.1 -
        collarNormalMomentum surface data field first second initial terminal height length regularizer scale point.2.val point.1 ∧
    actual.intrinsicMomentumNormSq point =
      (collarNormalMomentum surface data field first second initial terminal height length regularizer scale point.2.val point.1) ^ 2 +
      (collarTangentialMomentumSize surface data field first second initial terminal length scale point.2.val point.1) ^ 2 := by
  let lapse := collarLapse first second scale
  let factor := collarFactor first second initial terminal length scale
  let coefficient := collarCoefficient initial terminal length
  let correction := CollarConstraint.fullCorrection terminal height length regularizer
  have hlapse := collarLapse_joint_smooth first second scale hfirst hsecond hfirstPositive hsecondPositive
  have hfactor := collarFactor_joint_smooth first second initial terminal length scale
    hfirst hsecond hinitial hfirstPositive hsecondPositive
  have hcoefficient := collarCoefficient_joint_smooth initial terminal length hinitial
  have hcorrection := CollarConstraint.fullCorrection_smooth terminal height length regularizer hterminal hregularizer
  have hpositive := fun point => collarLapse_positive first second scale hscale point
  have hevolution (point : S × ℝ) :
      deriv (fun time => factor (point.1, time)) point.2 = -lapse point * coefficient point := by
    have h := (collarFactor_time_derivative first second initial terminal length scale
      hfirst hsecond hinitial hfirstPositive hsecondPositive point.1 point.2).deriv
    simpa only [neg_mul] using h
  have h := ProductCollar.compact_pointwise_constraint_identities surface data lapse factor coefficient
    correction CollarConstraint.driftCutoff field hlapse hfactor hcoefficient hcorrection
    CollarConstraint.driftCutoff_smooth hfield hpositive hevolution point hleft hright
  have henergy := h.1
  have hnorm := h.2
  change _ = ProductCollar.nullConstraintExpression surface data lapse factor (collarDrift field)
      (point.1, point.2.val) -
    ProductCollar.normalConstraintExpression surface data lapse factor coefficient correction (collarDrift field)
      (point.1, point.2.val) at henergy
  rw [collar_nullConstraintExpression, collar_normalConstraintExpression surface data field first second initial
    terminal height length regularizer scale hfield hfirst hsecond hfirstPositive hsecondPositive hscale] at henergy
  change _ = (ProductCollar.normalConstraintExpression surface data lapse factor coefficient correction
      (collarDrift field) (point.1, point.2.val)) ^ 2 +
    Real.exp (-(2 * factor (point.1, point.2.val))) *
      surface.inducedMetric data point.1
        (ProductCollar.tangentialConstraintVector surface data lapse coefficient field CollarConstraint.driftCutoff
          (point.1, point.2.val))
        (ProductCollar.tangentialConstraintVector surface data lapse coefficient field CollarConstraint.driftCutoff
          (point.1, point.2.val)) at hnorm
  rw [collar_normalConstraintExpression surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hfirstPositive hsecondPositive hscale,
    collar_tangentialConstraint_normSquare] at hnorm
  exact ⟨henergy, hnorm⟩

theorem constructedCompactCollar_energy_margin
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (terminal height length regularizer scale margin : ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (hterminal : 0 ≤ terminal) (hregularizer : 0 < regularizer) (hscale : 0 < scale)
    (hmargin : ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
      margin ≤ collarNullEnergy surface data field first second initial terminal length scale time point -
        collarNormalMomentum surface data field first second initial terminal height length regularizer scale time point -
        Real.sqrt ((collarNormalMomentum surface data field first second initial
            terminal height length regularizer scale time point) ^ 2 +
          (collarTangentialMomentumSize surface data field first second initial terminal length scale time point) ^ 2)) :
    let actual := constructedCompactCollarInitialData surface data field first second initial
      terminal height length regularizer scale hfield hfirst hsecond hinitial
      hfirstPositive hsecondPositive hterminal hregularizer hscale
    ∀ point : S × Set.Icc (0 : ℝ) 1,
      margin ≤ actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point) := by
  let actual := constructedCompactCollarInitialData surface data field first second initial
    terminal height length regularizer scale hfield hfirst hsecond hinitial
    hfirstPositive hsecondPositive hterminal hregularizer hscale
  apply CollarConstraint.continuous_energy_margin_on_closed_interval 0 1 (by norm_num)
    actual.intrinsicEnergyDensity actual.intrinsicMomentumNormSq
    actual.intrinsicEnergyDensity_smooth.continuous actual.intrinsicMomentumNormSq_smooth.continuous margin
  intro point hleft hright
  have h := constructedCompactCollar_constraint_profiles surface data field first second initial
    terminal height length regularizer scale hfield hfirst hsecond hinitial
    hfirstPositive hsecondPositive hterminal hregularizer hscale point hleft hright
  change margin ≤ actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point)
  rw [h.1, h.2]
  exact hmargin point.2.val point.2.property point.1

theorem exists_concrete_compact_collar_strict_dec
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (field : SurfaceVectorField S) (first second initial : S → ℝ)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (hfirst : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first)
    (hsecond : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second)
    (hinitial : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ initial)
    (hfirstPositive : ∀ point, 0 < first point) (hsecondPositive : ∀ point, 0 < second point)
    (gap tolerance : ℝ) (hgap : 0 < gap) (htolerance : 0 < tolerance)
    (hoperator : ∀ parameter ∈ Icc (0 : ℝ) 1, ∀ point,
      gap * logLapseInterpolation first second parameter point ≤
        surface.surfaceDriftOperator data (surface.gaussCurvature data) (parameter • field)
          (logLapseInterpolation first second parameter) point) :
    ∃ terminal scale height length regularizer : ℝ,
      ∃ hterminal : 0 ≤ terminal, ∃ hscale : 0 < scale, ∃ hregularizer : 0 < regularizer,
        let actual := constructedCompactCollarInitialData surface data field first second initial
          terminal height length regularizer scale hfield hfirst hsecond hinitial
          hfirstPositive hsecondPositive hterminal hregularizer hscale
        0 < height ∧ 0 < length ∧ length < 1 / 8 ∧
        (∀ point : S × Set.Icc (0 : ℝ) 1,
          gap / 4 ≤ actual.intrinsicEnergyDensity point - Real.sqrt (actual.intrinsicMomentumNormSq point)) ∧
        (∀ point : S × Set.Icc (0 : ℝ) 1,
          Real.sqrt (actual.intrinsicMomentumNormSq point) < actual.intrinsicEnergyDensity point) ∧
        ∀ time ∈ Icc (0 : ℝ) 1, ∀ point : S,
          (1 + tolerance)⁻¹ ^ 2 ≤
            Real.exp (2 * collarFactor first second initial terminal length scale (point, time)) := by
  obtain ⟨terminal, scale, height, length, regularizer, hterminal, hscale, hheight,
      hlength, hlengthSmall, hregularizer, _hheightLength, _hterminalBound, hprofile⟩ :=
    exists_concrete_collar_parameter_margin surface data field first second initial
      hfield hfirst hsecond hinitial hfirstPositive hsecondPositive gap tolerance hgap htolerance hoperator
  have hmargin := constructedCompactCollar_energy_margin surface data field first second initial
    terminal height length regularizer scale (gap / 4) hfield hfirst hsecond hinitial
    hfirstPositive hsecondPositive hterminal.le hregularizer hscale
    (fun time htime point => (hprofile time htime point).2.2)
  refine ⟨terminal, scale, height, length, regularizer, hterminal.le, hscale, hregularizer,
    hheight, hlength, hlengthSmall, hmargin, ?_, ?_⟩
  · intro point
    have h := hmargin point
    linarith only [h, hgap]
  · intro time htime point
    exact (hprofile time htime point).1

end

end JSPPenrose.EmbeddedSurface
