import JSPPenrose.ContinuousWeightedFormCongruence
import JSPPenrose.WithinPrincipalBounds

/-! The closed within-profile fields define exactly the original interior weighted form. -/



set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.IntrinsicFixedProfileWithin

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Filter Manifold MeasureTheory Set
open ManifoldMixedGraph
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance closedProfileCoefficientMeasurableSpace : MeasurableSpace M := borel M
local instance closedProfileCoefficientBorelSpace : BorelSpace M := ⟨rfl⟩

theorem exists_within_profile_coefficient_of_original
    (data : SmoothInitialData M) (region : Set M)
    (hunique : UniqueMDiffOn (𝓡∂ 3) region) (prescribed function : M → ℝ)
    (scale : ℝ) (hscale : 0 < scale)
    (hprescribed : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 prescribed region)
    (hfunction : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function region)
    (coefficient : ContinuousIntrinsicWeightedCoefficient data (interior region))
    (htensor : coefficient.tensor = IntrinsicFixedProfileSecondMap.principalTensor data prescribed function scale hscale)
    (hweight : coefficient.weight = IntrinsicFixedProfileSecondMap.conformalWeight data prescribed function scale hscale)
    (hcompact : IsCompact (closure (interior region))) :
    ∃ withinCoefficient : ContinuousIntrinsicWeightedCoefficient data (interior region),
      withinCoefficient.tensor = principalTensor data region prescribed function scale hscale ∧
      withinCoefficient.weight = conformalWeight data region prescribed function scale hscale ∧
      withinCoefficient.form hcompact = coefficient.form hcompact ∧
      (∀ point first second, withinCoefficient.tensor point first second =
        withinCoefficient.tensor point second first) ∧
      (∀ point (vector : SpatialTangent point), vector ≠ 0 →
        0 < withinCoefficient.tensor point vector vector) ∧
      ∀ point, 0 < withinCoefficient.weight point := by
  have hprincipalOn := principalTensor_contMDiffOn_one data region hunique
    prescribed function scale hscale hprescribed hfunction
  have hweightOn := (scalar_fields_contMDiffOn_one data region hunique
    prescribed function scale hscale hprescribed hfunction).1
  have hprincipalAt : ∀ point ∈ interior region, ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 0
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (principalTensor data region prescribed function scale hscale other)) point := by
    intro point hp
    exact ((hprincipalOn point (interior_subset hp)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hp)).of_le (by norm_num)
  have hweightAt : ∀ point ∈ interior region,
      ContinuousAt (conformalWeight data region prescribed function scale hscale) point := by
    intro point hp
    exact ((hweightOn point (interior_subset hp)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hp)).continuousAt
  have hprincipalEq : ∀ ⦃p⦄, p ∈ interior region → principalTensor data region prescribed function scale hscale p = coefficient.tensor p := by
    intro point hp
    exact (principalTensor_eq_of_mem_interior data region prescribed function scale hscale hp).trans
      (congrFun htensor point).symm
  have hweightEq : EqOn (conformalWeight data region prescribed function scale hscale)
      coefficient.weight (interior region) := by
    intro point hp
    exact (fields_eq_of_mem_interior data region prescribed function scale hscale hp).2.1.trans
      (congrFun hweight point).symm
  let withinCoefficient := coefficient.replaceFields
    (principalTensor data region prescribed function scale hscale)
    (conformalWeight data region prescribed function scale hscale)
    hprincipalAt hweightAt hprincipalEq hweightEq
  refine ⟨withinCoefficient, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact coefficient.replaceFields_form_eq hcompact _ _ hprincipalAt hweightAt hprincipalEq hweightEq
  · exact principalTensor_symmetric data region prescribed function scale hscale
  · exact principalTensor_pos data region prescribed function scale hscale
  · exact conformalWeight_pos data region prescribed function scale hscale

end

end JSPPenrose.IntrinsicFixedProfileWithin
