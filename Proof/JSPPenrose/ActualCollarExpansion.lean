module

public import JSPPenrose.SmoothCollarDefiningFamily
public import JSPPenrose.CollarSliceNormal
public import JSPPenrose.NormalCollarVariation

/-!
The same actual collar and one global defining function realize the
first variation of either geometric null expansion at a marginal
surface. Each nearby slice is an embedded regular level surface.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.EmbeddedSurface.UnitNormalField

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace S] [CompactSpace S] [Nonempty S]
  [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem exists_actual_collar_expansion_variation (normal : surface.UnitNormalField data)
    (hinterior : ∀ point, (𝓡∂ 3).IsInteriorPoint (surface.map point))
    (speed : S → ℝ) (hspeed : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ speed)
    (hpositive : ∀ point, 0 < speed point)
    (sign : HorizonSign) (hmarginal : ∀ point, normal.nullExpansion sign point = 0) :
    ∃ function : M → ℝ, ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function ∧ HasCompactSupport function ∧
      ∃ radius > (0 : ℝ), ∃ collar : OpenPartialHomeomorph (ℝ × S) M,
      collar.source = Ioo (-radius) radius ×ˢ (univ : Set S) ∧
      (∀ point, collar (0, point) = surface.map point) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ collar collar.source ∧
      ContMDiffOn (𝓡∂ 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ collar.symm collar.target ∧
      collar.target ⊆ (𝓡∂ 3).interior M ∧
      (∀ ambient ∈ collar.target, mvfderiv (I := 𝓡∂ 3) function ambient ≠ 0) ∧
      (∀ parameter, |parameter| < radius → ∀ point, function (collar (parameter, point)) = parameter) ∧
      (∀ parameter, |parameter| < radius →
        IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (fun point => collar (parameter, point))) ∧
      (∀ point, data.unitGradient function (surface.map point) = normal.value point) ∧
      (∀ point, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 3)
        (fun parameter => collar (parameter, point)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (speed point • normal.value point))) ∧
      ∀ point, HasDerivAt (fun parameter => data.levelMeanCurvature function (collar (parameter, point)) +
        sign.factor * data.levelTensorTrace function (collar (parameter, point)))
        (surface.surfaceDriftOperator data (normal.stabilityPotential sign)
          (normal.signedStabilityDrift sign) speed point) 0 := by
  obtain ⟨function, hfunction, hcompact, radius, hradius, collar, hsource, hzero,
      hforward, hinverse, hinteriorTarget, hregular, hlevel, hslices, hnormal, hvelocity⟩ :=
    normal.exists_smooth_regular_defining_family hinterior speed hspeed hpositive
  have hpointTarget (point : S) : surface.map point ∈ collar.target := by
    rw [← hzero point]
    apply collar.map_source
    rw [hsource]
    exact ⟨⟨neg_lt_zero.mpr hradius, hradius⟩, mem_univ point⟩
  have hunitNorm (point : S) : data.tangentNorm (surface.map point) (normal.value point) = 1 := by
    rw [SmoothInitialData.tangentNorm, (normal.isUnitNormal point).1, Real.sqrt_one]
  have hspeedValue (point : S) :
      1 / data.tangentNorm (surface.map point) (data.gradient function (surface.map point)) = speed point := by
    rw [(hnormal point).1, data.tangentNorm_smul, hunitNorm, mul_one,
      abs_of_pos (inv_pos.mpr (hpositive point)), one_div, inv_inv]
  refine ⟨function, hfunction, hcompact, radius, hradius, collar, hsource, hzero,
    hforward, hinverse, hinteriorTarget, hregular, hlevel, hslices, (fun point => (hnormal point).2), hvelocity, ?_⟩
  intro point
  let chart := interiorSmoothCoordinateChart (surface.map point)
  exact normal.hasDerivAt_collar_expansion_at_marginal sign chart
    (mem_interiorSmoothCoordinateChart_source (hinterior point)) function hfunction
    (hregular _ (hpointTarget point)) (Eventually.of_forall fun other => (hnormal other).2)
    (hmarginal point) speed (Eventually.of_forall hspeedValue) (hspeed point)
    (fun parameter => collar (parameter, point)) (hzero point) (hvelocity point)

end

end JSPPenrose.EmbeddedSurface.UnitNormalField
