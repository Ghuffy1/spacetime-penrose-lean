module

public import JSPPenrose.PrescribedStabilityVariation
public import JSPPenrose.NormalCurveDerivative
public import JSPPenrose.LevelExpansionShift

/-!
The signed expansion derivative at a marginal zero slice is evaluated
on the actual common collar curve. The existing level-set first
variation transfers because the two curves have the same first jet.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S] {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem hasDerivAt_collar_expansion_at_marginal
    (normal : surface.UnitNormalField data) (sign : HorizonSign)
    (chart : SmoothCoordinateChart M) {point : S}
    (hpoint : surface.map point ∈ chart.chart.source)
    (function : M → ℝ) (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hregular : mvfderiv (I := 𝓡∂ 3) function (surface.map point) ≠ 0)
    (hagrees : ∀ᶠ other in 𝓝 point,
      data.unitGradient function (surface.map other) = normal.value other)
    (hmarginal : normal.nullExpansion sign point = 0)
    (speed : S → ℝ)
    (hspeed : ∀ᶠ other in 𝓝 point,
      1 / data.tangentNorm (surface.map other) (data.gradient function (surface.map other)) = speed other)
    (hspeedSmooth : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed point)
    (curve : ℝ → M) (hcurveZero : curve 0 = surface.map point)
    (hvelocity : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) curve 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point))) :
    HasDerivAt (fun parameter => data.levelMeanCurvature function (curve parameter) +
      sign.factor * data.levelTensorTrace function (curve parameter))
      (surface.surfaceDriftOperator data (normal.stabilityPotential sign)
        (normal.signedStabilityDrift sign) speed point) 0 := by
  obtain ⟨reference, hrefZero, _hrefSmooth, hrefVelocity, _hrefLevel, hrefExpansion⟩ :=
    normal.exists_signed_nullExpansion_firstVariation_at_marginal sign chart hpoint
      function (fun _ => 1) hfunction contMDiff_const hregular hagrees hmarginal
  let expansion : M → ℝ := fun ambient => data.levelMeanCurvature function ambient +
    sign.factor * data.levelTensorTrace function ambient
  have hrefFixed : HasDerivAt (expansion ∘ reference)
      (surface.surfaceDriftOperator data (normal.stabilityPotential sign)
        (normal.signedStabilityDrift sign)
        (fun other => 1 / data.tangentNorm (surface.map other)
          (data.gradient function (surface.map other))) point) 0 := by
    apply hrefExpansion.congr_of_eventuallyEq
    exact Eventually.of_forall fun parameter => by
      dsimp only [Function.comp_def, expansion]
      simp only [mul_one]
      rw [data.levelMeanCurvature_sub_const function hfunction,
        data.levelTensorTrace_sub_const function hfunction]
  have hoperator := surface.surfaceDriftOperator_eq_of_eventuallyEq data
    (normal.stabilityPotential sign) (normal.signedStabilityDrift sign) hspeed hspeedSmooth
  have hrefKnown : HasDerivAt (expansion ∘ reference)
      (surface.surfaceDriftOperator data (normal.stabilityPotential sign)
        (normal.signedStabilityDrift sign) speed point) 0 :=
    hrefFixed.congr_deriv hoperator
  have hrefActual : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3) reference 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point)) := by
    simpa only [hspeed.self_of_nhds] using hrefVelocity
  have hsmooth : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) expansion (reference 0) := by
    rw [hrefZero]
    exact (data.levelExpansion_smoothAt function hfunction sign hregular).mdifferentiableAt (by simp)
  exact hasDerivAt_transfer_same_velocity expansion reference curve 0
    (hrefZero.trans hcurveZero.symm) hsmooth (speed point • normal.value point)
    hrefActual hvelocity hrefKnown

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
