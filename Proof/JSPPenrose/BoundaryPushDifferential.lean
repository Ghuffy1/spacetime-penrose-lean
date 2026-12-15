module

public import JSPPenrose.BoundaryPushComposition

/-!
The global inward maps have injective differentials, including at the original
boundary. This property is preserved by finite composition and permits
transporting smooth immersed surfaces through the deformation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Filter Manifold Set Topology
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem boundaryChartMap_mfderiv_injective [T2Space M] (center : M)
    (coordinateMap : SpatialPoint → SpatialPoint) (hsmooth : ContDiff ℝ ∞ coordinateMap)
    (hinjective : ∀ coordinate, Function.Injective (fderiv ℝ coordinateMap coordinate))
    (hmaps : MapsTo coordinateMap (extChartAt (𝓡∂ 3) center).target
      (extChartAt (𝓡∂ 3) center).target)
    {motionSet : Set M} (hcompact : IsCompact motionSet)
    (hsource : motionSet ⊆ (extChartAt (𝓡∂ 3) center).source)
    (hfixed : ∀ point ∈ (extChartAt (𝓡∂ 3) center).source, point ∉ motionSet →
      coordinateMap ((extChartAt (𝓡∂ 3) center) point) = (extChartAt (𝓡∂ 3) center) point)
    (point : M) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (boundaryChartMap center coordinateMap) point) := by
  let chart := extChartAt (𝓡∂ 3) center
  by_cases hpoint : point ∈ chart.source
  · let innerMap := coordinateMap ∘ chart
    have hchart : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point :=
      mdifferentiableAt_extChartAt (by simpa only [chart, extChartAt_source] using hpoint)
    have hcoordinate : MDifferentiableAt 𝓘(ℝ, SpatialPoint) 𝓘(ℝ, SpatialPoint)
        coordinateMap (chart point) :=
      (hsmooth.differentiable (by simp) (chart point)).mdifferentiableAt
    have hinner : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) innerMap point :=
      hcoordinate.comp point hchart
    have htarget : innerMap point ∈ chart.target := hmaps (chart.map_source hpoint)
    have hinverse : MDifferentiableWithinAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3)
        chart.symm (range (𝓡∂ 3)) (innerMap point) :=
      mdifferentiableWithinAt_extChartAt_symm htarget
    have hpreimage : innerMap ⁻¹' range (𝓡∂ 3) ∈ 𝓝[univ] point := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_extChartAt_source center).mem_nhds hpoint)] with other hother
      exact extChartAt_target_subset_range center (hmaps (chart.map_source hother))
    have hcomposition := mfderivWithin_comp_of_preimage_mem_nhdsWithin point hinverse
      hinner.mdifferentiableWithinAt hpreimage (uniqueMDiffWithinAt_univ (I := 𝓡∂ 3))
    simp only [mfderivWithin_univ] at hcomposition
    have hlocal : boundaryChartMap center coordinateMap =ᶠ[𝓝 point]
        chart.symm ∘ innerMap := by
      filter_upwards [(isOpen_extChartAt_source center).mem_nhds hpoint] with other hother
      exact ChartLocalization.localize_of_mem (extendedChart center) coordinateMap hother
    rw [hlocal.mfderiv_eq, hcomposition, mfderiv_comp point hcoordinate hchart,
      mfderiv_eq_fderiv]
    exact (isInvertible_mfderivWithin_extChartAt_symm htarget).injective.comp
      ((hinjective (chart point)).comp (isInvertible_mfderiv_extChartAt hpoint).injective)
  · have houtside : point ∉ motionSet := fun hmember => hpoint (hsource hmember)
    have hlocal : boundaryChartMap center coordinateMap =ᶠ[𝓝 point] id := by
      filter_upwards [hcompact.isClosed.isOpen_compl.mem_nhds houtside] with other hother
      exact boundaryChartMap_eq_self_off center coordinateMap hfixed hother
    rw [hlocal.mfderiv_eq, mfderiv_id]
    exact Function.injective_id

namespace BoundaryLocalPush

theorem map_mfderiv_injective [T2Space M] {center : M} (push : BoundaryLocalPush center)
    {parameter : ℝ} (hparameter : 0 ≤ parameter) (hsmall : parameter < push.radius)
    (point : M) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (push.map parameter) point) := by
  have hregular := push.coordinate_regular parameter (by rwa [abs_of_nonneg hparameter])
  apply boundaryChartMap_mfderiv_injective center _
    (BoundaryModel.inwardPush_contDiff push.cutoff_smooth parameter)
    (fun coordinate => (hregular.2 coordinate).injective)
    (push.maps_target parameter hparameter hsmall) push.motionSet_compact push.motionSet_source
    ?_ point
  intro other hsource houtside
  exact BoundaryModel.inwardPush_of_zero _ _ _ (push.cutoff_zero_off other hsource houtside)

end BoundaryLocalPush

namespace BoundaryPushFamily

theorem compose_mfderiv_injective [T2Space M] (pushes : ∀ point : M, BoundaryLocalPush point)
    (points : List M) {parameter : ℝ} (hparameter : 0 ≤ parameter)
    (hsmall : parameter < radius pushes points) (point : M) :
    Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (compose pushes points parameter) point) := by
  induction points with
  | nil =>
      simp only [compose, mfderiv_id]
      intro first second hequal
      exact hequal
  | cons center rest ih =>
      have hfirst := hsmall.trans_le (min_le_left (pushes center).radius (radius pushes rest))
      have hrest := hsmall.trans_le (min_le_right (pushes center).radius (radius pushes rest))
      change Function.Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3)
        ((pushes center).map parameter ∘ compose pushes rest parameter) point)
      have hfirstDiff := ((pushes center).map_contMDiff hparameter hfirst).mdifferentiable
        (by simp) (compose pushes rest parameter point)
      have hrestDiff := (compose_contMDiff pushes rest hparameter hrest).mdifferentiable
        (by simp) point
      rw [mfderiv_comp point hfirstDiff hrestDiff]
      exact ((pushes center).map_mfderiv_injective hparameter hfirst _).comp (ih hrest)

end BoundaryPushFamily

end

end JSPPenrose
