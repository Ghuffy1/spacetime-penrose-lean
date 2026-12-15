import JSPPenrose.SurfacePrincipalPair
import JSPPenrose.SurfaceUniformLapse
import JSPPenrose.SurfaceGroundStateEnergy
import JSPPenrose.StabilityGreenIdentity

/-!
A positive supersolution for a lower potential controls the true positive
eigenfunctions of the higher potential, both with the original drift and
with zero drift. Their logarithmic interpolation has a uniform positive
operator bound for every drift parameter in the unit interval.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [Nonempty S]

local instance surfaceUniformPositiveLapseInstance0 : MeasurableSpace M := borel M
local instance surfaceUniformPositiveLapseInstance1 : BorelSpace M := ⟨rfl⟩
local instance surfaceUniformPositiveLapseInstance2 : MeasurableSpace S := borel S
local instance surfaceUniformPositiveLapseInstance3 : BorelSpace S := ⟨rfl⟩

omit [T2Space M] [T2Space S] [CompactSpace S] [PreconnectedSpace S] [Nonempty S] in
theorem surfaceDriftOperator_potential_difference (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (first second function : S → ℝ)
    (field : SurfaceVectorField S) (point : S) :
    surface.surfaceDriftOperator data second field function point =
      surface.surfaceDriftOperator data first field function point +
        (second point - first point) * function point := by
  unfold surfaceDriftOperator
  ring

omit [PreconnectedSpace S] [Nonempty S] in
theorem surfaceQuadraticEnergy_eq_eigenvalue_mass_of_zero_drift
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (potential function : S → ℝ) (eigenvalue : ℝ) (hpotential : Continuous potential)
    (hfunction : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ function)
    (hequation : ∀ point, surface.surfaceDriftOperator data potential 0 function point =
      eigenvalue * function point) :
    surface.surfaceQuadraticEnergy data potential function =
      eigenvalue * ∫ point, function point ^ 2 ∂surface.inducedAreaMeasure data := by
  have hgradient := surface.continuous_integrable_inducedArea data
    (surface.surface_gradient_pairing_continuous data hfunction hfunction)
  have hpotentialTerm := surface.continuous_integrable_inducedArea data
    (hpotential.mul (hfunction.continuous.pow 2))
  have hlaplacian : Continuous (surface.surfaceLaplacian data function) :=
    (show ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.surfaceLaplacian data function) from
      fun point => surface.surfaceLaplacian_smoothAt data hfunction.contMDiffAt).continuous
  have hlapTerm := surface.continuous_integrable_inducedArea data
    (hfunction.continuous.mul hlaplacian)
  have hzeroDivergence (point : S) : surface.surfaceDivergence data (0 : SurfaceVectorField S) point = 0 := by
    unfold surfaceDivergence
    rw [(surface.surfaceConnection data).zero]
    simp
  have hformula (point : S) : -surface.surfaceLaplacian data function point +
      potential point * function point = eigenvalue * function point := by
    have h := hequation point
    unfold surfaceDriftOperator at h
    rw [hzeroDivergence] at h
    simpa only [Pi.zero_apply, map_zero, zero_apply, mul_zero,
      zero_add, add_zero, sub_zero] using h
  erw [surfaceQuadraticEnergy, integral_add hgradient hpotentialTerm,
    surface.integral_surface_gradient_pairing data function function hfunction hfunction]
  calc
    _ = ∫ point, - (function point * surface.surfaceLaplacian data function point) +
        potential point * function point ^ 2 ∂surface.inducedAreaMeasure data := by
      erw [integral_add hlapTerm.neg hpotentialTerm, integral_neg]
      rfl
    _ = ∫ point, eigenvalue * function point ^ 2 ∂surface.inducedAreaMeasure data := by
      apply integral_congr_ae
      exact Eventually.of_forall fun point => by
        have h := congrArg (fun value : ℝ => value * function point) (hformula point)
        nlinarith [h]
    _ = _ := integral_const_mul _ _

theorem exists_uniform_positive_log_lapse_of_stable_lower_potential
    (surface : EmbeddedSurface M S) (data : SmoothInitialData M)
    (lowerPotential targetPotential : S → ℝ)
    (hlower : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ lowerPotential)
    (htarget : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ targetPotential)
    (field : SurfaceVectorField S)
    (hfield : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point => TotalSpace.mk' SurfacePoint point (field point)))
    (margin : ℝ) (_hmargin : 0 < margin)
    (hgap : ∀ point, lowerPotential point + margin ≤ targetPotential point)
    (supersolution : S → ℝ)
    (hsupersolution : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ supersolution)
    (hpositive : ∀ point, 0 < supersolution point)
    (hstable : ∀ point, 0 ≤ surface.surfaceDriftOperator data lowerPotential field supersolution point) :
    ∃ (first second : C(S, ℝ)) (firstValue secondValue : ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      margin ≤ firstValue ∧ margin ≤ secondValue ∧
      (∀ point, surface.surfaceDriftOperator data targetPotential field first point = firstValue * first point) ∧
      (∀ point, surface.surfaceDriftOperator data targetPotential 0 second point = secondValue * second point) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun pair : ℝ × S => logLapseInterpolation first second pair.1 pair.2) ∧
      (∀ parameter point, 0 < logLapseInterpolation first second parameter point) ∧
      (∀ parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ point,
        margin * logLapseInterpolation first second parameter point ≤
          surface.surfaceDriftOperator data targetPotential (parameter • field)
            (logLapseInterpolation first second parameter) point) := by
  obtain ⟨lowerValue, lowerFirst, lowerAdjoint, hlowerFirst, _hlowerAdjoint,
    hlowerFirstPositive, _hlowerAdjointPositive, hlowerEquation, _hlowerAdjointEquation, hlowerBound⟩ :=
    surface.exists_smooth_positive_surface_principal_pair data lowerPotential hlower field hfield
  have hlowerNonnegative : 0 ≤ lowerValue :=
    hlowerBound supersolution 0 hsupersolution hpositive (by
      intro point
      simpa only [zero_mul] using hstable point)
  have hzeroField : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun point : S => TotalSpace.mk' SurfacePoint point ((0 : SurfaceVectorField S) point)) := by
    intro point
    exact contMDiffAt_zeroSection ℝ (SurfaceTangent : S → Type _)
  obtain ⟨firstValue, first, _firstAdjoint, hfirst, _hfirstAdjoint,
    hfirstPositive, _hfirstAdjointPositive, hfirstEquation, _hfirstAdjointEquation, hfirstBound⟩ :=
    surface.exists_smooth_positive_surface_principal_pair data targetPotential htarget field hfield
  obtain ⟨secondValue, second, hsecond, hsecondPositive, hsecondEquation⟩ :=
    SurfaceEnergy.exists_smooth_positive_surface_drift_eigenfunction surface data targetPotential htarget
      0 hzeroField
  have hfirstValue : margin ≤ firstValue := by
    apply hfirstBound supersolution margin hsupersolution hpositive
    intro point
    rw [surface.surfaceDriftOperator_potential_difference data lowerPotential targetPotential
      supersolution field point]
    have hgapPoint := mul_le_mul_of_nonneg_right (hgap point) (hpositive point).le
    nlinarith [hstable point]
  have hmass : 0 < ∫ point, second point ^ 2 ∂surface.inducedAreaMeasure data := by
    have h := surface.integral_positive_product data second second hsecond.continuous hsecond.continuous
      hsecondPositive hsecondPositive
    simpa only [pow_two] using h
  have hquadraticLower : 0 ≤ surface.surfaceQuadraticEnergy data lowerPotential second := by
    have hbound := surface.surfaceQuadraticEnergy_ge_of_groundState data lowerPotential field
      lowerFirst second lowerValue hlower.continuous hfield hlowerFirst hlowerFirstPositive
      hsecond hlowerEquation
    exact (mul_nonneg hlowerNonnegative hmass.le).trans hbound
  have hquadraticGap : surface.surfaceQuadraticEnergy data lowerPotential second +
      margin * (∫ point, second point ^ 2 ∂surface.inducedAreaMeasure data) ≤
        surface.surfaceQuadraticEnergy data targetPotential second := by
    have hgradient := surface.continuous_integrable_inducedArea data
      (surface.surface_gradient_pairing_continuous data hsecond hsecond)
    have hlowerTerm := surface.continuous_integrable_inducedArea data
      (hlower.continuous.mul (hsecond.continuous.pow 2))
    have htargetTerm := surface.continuous_integrable_inducedArea data
      (htarget.continuous.mul (hsecond.continuous.pow 2))
    have hmassIntegrable := surface.continuous_integrable_inducedArea data (hsecond.continuous.pow 2)
    unfold surfaceQuadraticEnergy
    erw [
      ← integral_const_mul, ← integral_add (hgradient.add hlowerTerm) (hmassIntegrable.const_mul margin)]
    apply integral_mono ((hgradient.add hlowerTerm).add (hmassIntegrable.const_mul margin))
      (hgradient.add htargetTerm)
    intro point
    have h := mul_le_mul_of_nonneg_right (hgap point) (sq_nonneg (second point))
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    linarith only [h]
  have hsecondValue : margin ≤ secondValue := by
    have henergy := surface.surfaceQuadraticEnergy_eq_eigenvalue_mass_of_zero_drift data
      targetPotential second secondValue htarget.continuous hsecond hsecondEquation
    rw [henergy] at hquadraticGap
    exact (mul_le_mul_iff_left₀ hmass).mp ((le_add_of_nonneg_left hquadraticLower).trans hquadraticGap)
  refine ⟨first, second, firstValue, secondValue, hfirst, hsecond, hfirstPositive, hsecondPositive,
    hfirstValue, hsecondValue, hfirstEquation, hsecondEquation,
    logLapseInterpolation_joint_contMDiff hfirst hsecond hfirstPositive hsecondPositive,
    logLapseInterpolation_positive first second, ?_⟩
  intro parameter hparameterNonnegative hparameterAtMostOne point
  have hlowerBound := surface.logLapseInterpolation_operator_lower_bound data targetPotential field
    first second firstValue secondValue parameter hfield hfirst hsecond hfirstPositive hsecondPositive
    hfirstEquation hsecondEquation hparameterNonnegative hparameterAtMostOne point
  have hmarginBound := (le_min hfirstValue hsecondValue).trans hlowerBound
  have hpositiveLapse := logLapseInterpolation_positive first second parameter point
  exact (le_div_iff₀ hpositiveLapse).mp hmarginBound

end

end JSPPenrose.EmbeddedSurface
