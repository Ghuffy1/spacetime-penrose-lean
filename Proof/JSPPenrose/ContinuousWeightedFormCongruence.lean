import FrozenEnergyVariation

/-! Replacing coefficient fields by equal fields on the energy domain preserves the completed form. -/



namespace JSPPenrose.ManifoldMixedGraph.ContinuousIntrinsicWeightedCoefficient

noncomputable section
set_option maxHeartbeats 1400000

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance formCongruenceMeasurableSpace : MeasurableSpace M := borel M
local instance formCongruenceBorelSpace : BorelSpace M := ⟨rfl⟩

variable {data : SmoothInitialData M} {domain : Set M}

def replaceFields (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (htensor : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 0
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (tensor other)) point)
    (hweight : ∀ point ∈ domain, ContinuousAt weight point)
    (htensorEq : ∀ ⦃p⦄, p ∈ domain → tensor p = coefficient.tensor p)
    (hweightEq : EqOn weight coefficient.weight domain) :
    ContinuousIntrinsicWeightedCoefficient data domain where
  tensor := tensor
  weight := weight
  tensor_continuous := htensor
  weight_continuous_at := hweight
  upper := coefficient.upper
  upper_nonneg := coefficient.upper_nonneg
  upper_bound := by
    intro point hp left right
    rw [htensorEq hp, hweightEq hp]
    exact coefficient.upper_bound point hp left right
  lower := coefficient.lower
  lower_pos := coefficient.lower_pos
  lower_bound := by
    intro point hp vector
    rw [htensorEq hp, hweightEq hp]
    exact coefficient.lower_bound point hp vector

theorem form_eq_of_weighted_tensor_eq
    (hcompact : IsCompact (closure domain))
    (first second : ContinuousIntrinsicWeightedCoefficient data domain)
    (hequal : ∀ point ∈ domain, ∀ left right : SpatialTangent point,
      4 * first.weight point * first.tensor point left right =
        4 * second.weight point * second.tensor point left right) :
    first.form hcompact = second.form hcompact := by
  ext left right
  have hbound := form_difference_le hcompact first second 0 (le_refl 0) (by
    intro point hp u v
    simp only [hequal point hp u v, sub_self, abs_zero, zero_mul, le_refl]) left right
  simpa only [zero_mul, abs_nonpos_iff, sub_eq_zero] using hbound

theorem replaceFields_form_eq
    (hcompact : IsCompact (closure domain))
    (coefficient : ContinuousIntrinsicWeightedCoefficient data domain)
    (tensor : IntrinsicTensorField M) (weight : M → ℝ)
    (htensor : ∀ point ∈ domain, ContMDiffAt (𝓡∂ 3)
      ((𝓡∂ 3).prod 𝓘(ℝ, SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)) 0
      (fun other => TotalSpace.mk' (SpatialPoint →L[ℝ] SpatialPoint →L[ℝ] ℝ)
        other (tensor other)) point)
    (hweight : ∀ point ∈ domain, ContinuousAt weight point)
    (htensorEq : ∀ ⦃p⦄, p ∈ domain → tensor p = coefficient.tensor p)
    (hweightEq : EqOn weight coefficient.weight domain) :
    (coefficient.replaceFields tensor weight htensor hweight htensorEq hweightEq).form hcompact =
      coefficient.form hcompact := by
  apply form_eq_of_weighted_tensor_eq hcompact
  intro point hp left right
  change 4 * weight point * tensor point left right = _
  rw [htensorEq hp, hweightEq hp]

end

end JSPPenrose.ManifoldMixedGraph.ContinuousIntrinsicWeightedCoefficient
