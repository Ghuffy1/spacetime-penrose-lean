import JSPPenrose.SurfaceStabilityGap
import JSPPenrose.SurfaceUniformPositiveLapse
import JSPPenrose.SurfaceStrongMaximum

/-!
The actual signed stability potential on a compact strictly dominant-energy
surface has a positive potential gap. An explicit positive stability
supersolution then yields the uniform positive logarithmic lapse family.
-/

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Manifold
open scoped ContDiff Manifold Topology

variable {M S : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  [CompactSpace S] [PreconnectedSpace S] [Nonempty S]
variable {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

omit [T2Space M] [T2Space S] [Nonempty S] in
theorem stability_supersolution_positive (normal : surface.UnitNormalField data)
    (sign : HorizonSign) (supersolution : S → ℝ)
    (hsupersolution : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ supersolution)
    (hnonnegative : ∀ point, 0 ≤ supersolution point)
    (hnonzero : ∃ point, supersolution point ≠ 0)
    (hstable : ∀ point, 0 ≤ surface.surfaceDriftOperator data (normal.stabilityPotential sign)
      (normal.signedStabilityDrift sign) supersolution point) :
    ∀ point, 0 < supersolution point := by
  obtain ⟨threshold, hthreshold⟩ := surface.exists_shifted_surface_strong_maximum_threshold data
    (normal.stabilityPotential sign) (normal.stabilityPotential_smooth sign).continuous
    (normal.signedStabilityDrift sign) (normal.signedStabilityDrift_smooth sign)
  let shift := max threshold 0
  apply hthreshold shift (le_max_left _ _) supersolution hsupersolution hnonnegative ?_ hnonzero
  intro point
  exact add_nonneg (hstable point) (mul_nonneg (le_max_right threshold 0) (hnonnegative point))

theorem exists_uniform_positive_lapse_of_stability_supersolution
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (hstrict : ∀ point : S,
      Real.sqrt (data.intrinsicMomentumNormSq (surface.map point)) <
        data.intrinsicEnergyDensity (surface.map point))
    (supersolution : S → ℝ)
    (hsupersolution : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ supersolution)
    (hnonnegative : ∀ point, 0 ≤ supersolution point)
    (hnonzero : ∃ point, supersolution point ≠ 0)
    (hstable : ∀ point, 0 ≤ surface.surfaceDriftOperator data (normal.stabilityPotential sign)
      (normal.signedStabilityDrift sign) supersolution point) :
    ∃ margin : ℝ, 0 < margin ∧ ∃ (first second : C(S, ℝ)) (firstValue secondValue : ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ first ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ second ∧
      (∀ point, 0 < first point) ∧ (∀ point, 0 < second point) ∧
      margin ≤ firstValue ∧ margin ≤ secondValue ∧
      (∀ point, surface.surfaceDriftOperator data (surface.gaussCurvature data)
        (normal.signedStabilityDrift sign) first point = firstValue * first point) ∧
      (∀ point, surface.surfaceDriftOperator data (surface.gaussCurvature data) 0 second point =
        secondValue * second point) ∧
      ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun pair : ℝ × S => logLapseInterpolation first second pair.1 pair.2) ∧
      (∀ parameter point, 0 < logLapseInterpolation first second parameter point) ∧
      (∀ parameter, 0 ≤ parameter → parameter ≤ 1 → ∀ point,
        margin * logLapseInterpolation first second parameter point ≤
          surface.surfaceDriftOperator data (surface.gaussCurvature data)
            (parameter • normal.signedStabilityDrift sign)
            (logLapseInterpolation first second parameter) point) := by
  obtain ⟨margin, hmargin, hgap⟩ := normal.exists_uniform_stabilityPotential_gap hstrict
  have hgauss : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (surface.gaussCurvature data) :=
    fun point => surface.gaussCurvature_smooth data point
  have hpositive := normal.stability_supersolution_positive sign supersolution hsupersolution
    hnonnegative hnonzero hstable
  refine ⟨margin, hmargin, ?_⟩
  exact surface.exists_uniform_positive_log_lapse_of_stable_lower_potential data
    (normal.stabilityPotential sign) (surface.gaussCurvature data)
    (normal.stabilityPotential_smooth sign) hgauss (normal.signedStabilityDrift sign)
    (normal.signedStabilityDrift_smooth sign) margin hmargin (fun point => by
      have hpoint := hgap sign point
      linarith) supersolution hsupersolution hpositive hstable

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
