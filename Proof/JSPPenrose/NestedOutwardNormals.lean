module

public import JSPPenrose.SurfaceSubset
public import JSPPenrose.SurfaceOutwardNormal

/-!
At a common boundary point, inclusion of regular enclosed regions preserves
the outward direction. Consequently, active boundary components inherit the
same null expansions when bounded complementary cavities are filled.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem derivative_nonneg_of_sublevel_inclusion {first second : ℝ → ℝ}
    {firstDerivative secondDerivative : ℝ}
    (hfirst : HasDerivAt first firstDerivative 0) (hsecond : HasDerivAt second secondDerivative 0)
    (hfirstZero : first 0 = 0) (hsecondZero : second 0 = 0)
    (hpositive : 0 < firstDerivative)
    (hside : ∀ᶠ parameter in 𝓝 (0 : ℝ), first parameter ≤ 0 → second parameter ≤ 0) :
    0 ≤ secondDerivative := by
  have hfirstSlope : Tendsto (fun parameter => parameter⁻¹ * first parameter)
      (𝓝[<] (0 : ℝ)) (𝓝 firstDerivative) := by
    simpa only [zero_add, hfirstZero, sub_zero, smul_eq_mul] using
      hfirst.tendsto_slope_zero_left
  have hsecondSlope : Tendsto (fun parameter => parameter⁻¹ * second parameter)
      (𝓝[<] (0 : ℝ)) (𝓝 secondDerivative) := by
    simpa only [zero_add, hsecondZero, sub_zero, smul_eq_mul] using
      hsecond.tendsto_slope_zero_left
  apply ge_of_tendsto hsecondSlope
  filter_upwards [hfirstSlope.eventually (isOpen_Ioi.mem_nhds hpositive),
    hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with parameter hslope hsame hparameter
  have hparameterNegative : parameter < 0 := hparameter
  have hfirstNegative : first parameter < 0 := by
    apply lt_of_not_ge
    intro hnonnegative
    exact hslope.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (inv_nonpos.mpr hparameterNegative.le) hnonnegative)
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hparameterNegative.le)
    (hsame hfirstNegative.le)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem definingFunction_derivative_nonneg_of_sublevel_inclusion {first second : M → ℝ}
    (point : M) (vector : SpatialTangent point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point)
    (hfirstZero : first point = 0) (hsecondZero : second point = 0)
    (hpositive : 0 < mvfderiv (I := 𝓡∂ 3) first point vector)
    (hside : ∀ᶠ x in 𝓝 point, first x ≤ 0 → second x ≤ 0) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) second point vector := by
  apply derivative_nonneg_of_sublevel_inclusion
    (chartRay_comp_hasDerivAt point vector hinterior hfirst)
    (chartRay_comp_hasDerivAt point vector hinterior hsecond)
  · simpa only [Function.comp_apply, chartRay_zero] using hfirstZero
  · simpa only [Function.comp_apply, chartRay_zero] using hsecondZero
  · exact hpositive
  · have hcontinuous := chartRay_continuousAt_zero point vector hinterior
    change Tendsto _ _ (𝓝 (chartRay point vector 0)) at hcontinuous
    rw [chartRay_zero] at hcontinuous
    exact hcontinuous.eventually hside

namespace EmbeddedSurface.UnitNormalField

variable {S : Type*} [TopologicalSpace S] [ChartedSpace SurfacePoint S] [IsManifold (𝓡 2) ∞ S]
  {surface : EmbeddedSurface M S} {data : SmoothInitialData M}

theorem ext_value {first second : surface.UnitNormalField data}
    (hequal : ∀ point, first.value point = second.value point) : first = second := by
  cases first
  cases second
  simp only at hequal
  cases funext hequal
  rfl

end EmbeddedSurface.UnitNormalField

namespace ClosedSurface

theorem outwardNormal_restrict_value_of_region_subset
    (first second : ClosedSurface M) (data : SmoothInitialData M)
    {firstRegion secondRegion : Set M}
    (hfirstRegular : closure (interior firstRegion) = firstRegion)
    (hfirstFrontier : frontier firstRegion = range first.embedded.map)
    (hfirstInterior : ∀ point : first.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hsecondRegular : closure (interior secondRegion) = secondRegion)
    (hsecondFrontier : frontier secondRegion = range second.embedded.map)
    (hsecondInterior : ∀ point : second.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hregion : firstRegion ⊆ secondRegion) (hsurface : second.carrier ⊆ first.carrier)
    (point : second.carrier) :
    (first.restrictNormal second data hsurface
      (first.embedded.outwardUnitNormal data firstRegion hfirstRegular hfirstFrontier
        hfirstInterior)).value point =
      (second.embedded.outwardUnitNormal data secondRegion hsecondRegular hsecondFrontier
        hsecondInterior).value point := by
  let originalPoint : first.carrier := ⟨point.val, hsurface point.property⟩
  let firstNormal := first.embedded.outwardUnitNormal data firstRegion hfirstRegular hfirstFrontier
    hfirstInterior
  let secondNormal := second.embedded.outwardUnitNormal data secondRegion hsecondRegular hsecondFrontier
    hsecondInterior
  let firstFunction := first.embedded.outwardDefiningFunction firstRegion hfirstRegular
    hfirstFrontier hfirstInterior originalPoint
  let secondFunction := second.embedded.outwardDefiningFunction secondRegion hsecondRegular
    hsecondFrontier hsecondInterior point
  have hfirst := first.embedded.outwardDefiningFunction_spec firstRegion hfirstRegular
    hfirstFrontier hfirstInterior originalPoint
  have hsecond := second.embedded.outwardDefiningFunction_spec secondRegion hsecondRegular
    hsecondFrontier hsecondInterior point
  have hfirstPoint := hfirst.self_of_nhds
  have hsecondPoint := hsecond.self_of_nhds
  have hderivative : 0 ≤ mvfderiv (I := 𝓡∂ 3) secondFunction point.val
      (firstNormal.value originalPoint) := by
    apply definingFunction_derivative_nonneg_of_sublevel_inclusion point.val
      (firstNormal.value originalPoint) (hsecondInterior point)
      (hfirstPoint.1.mdifferentiableAt (by simp)) (hsecondPoint.1.mdifferentiableAt (by simp))
      (hfirstPoint.2.2.2.mp (mem_range_self originalPoint))
      (hsecondPoint.2.2.2.mp (mem_range_self point))
      (first.embedded.outwardUnitNormal_derivative_pos data firstRegion hfirstRegular
        hfirstFrontier hfirstInterior originalPoint hfirst)
    filter_upwards [hfirst, hsecond] with other hotherFirst hotherSecond
    exact fun hnonpositive => hotherSecond.2.2.1.mp
      (hregion (hotherFirst.2.2.1.mpr hnonpositive))
  apply second.embedded.unitNormal_eq_of_nonneg_pairing data point
    ((first.restrictNormal second data hsurface firstNormal).isUnitNormal point)
    (secondNormal.isUnitNormal point)
  change 0 ≤ data.metric.inner point.val (firstNormal.value originalPoint) (secondNormal.value point)
  rw [data.metric.symm]
  change 0 ≤ data.metric.inner point.val (data.unitGradient secondFunction point.val)
    (firstNormal.value originalPoint)
  rw [data.unitGradient_pairing]
  exact mul_nonneg (inv_nonneg.mpr (data.tangentNorm_nonneg _ _)) hderivative

theorem outwardNormal_restrict_of_region_subset
    (first second : ClosedSurface M) (data : SmoothInitialData M)
    {firstRegion secondRegion : Set M}
    (hfirstRegular : closure (interior firstRegion) = firstRegion)
    (hfirstFrontier : frontier firstRegion = range first.embedded.map)
    (hfirstInterior : ∀ point : first.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hsecondRegular : closure (interior secondRegion) = secondRegion)
    (hsecondFrontier : frontier secondRegion = range second.embedded.map)
    (hsecondInterior : ∀ point : second.carrier, (𝓡∂ 3).IsInteriorPoint (point : M))
    (hregion : firstRegion ⊆ secondRegion) (hsurface : second.carrier ⊆ first.carrier) :
    first.restrictNormal second data hsurface
      (first.embedded.outwardUnitNormal data firstRegion hfirstRegular hfirstFrontier hfirstInterior) =
      second.embedded.outwardUnitNormal data secondRegion hsecondRegular hsecondFrontier
        hsecondInterior := by
  apply EmbeddedSurface.UnitNormalField.ext_value
  exact first.outwardNormal_restrict_value_of_region_subset second data hfirstRegular hfirstFrontier
    hfirstInterior hsecondRegular hsecondFrontier hsecondInterior hregion hsurface

end ClosedSurface

end

end JSPPenrose
