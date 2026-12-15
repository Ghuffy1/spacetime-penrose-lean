module

public import JSPPenrose.MetricComparison
public import Mathlib.Topology.Order.Compact

/-!
Completeness of conformal initial data. A positive uniform lower bound
on the conformal factor controls the original distance by the new one.
Positive continuous factors converging to one at infinity have this bound.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold ENNReal

variable {M : Type*} [TopologicalSpace M]

theorem exists_positive_lowerBound_of_tendsto_one (factor : M → ℝ) (hcontinuous : Continuous factor)
    (hpositive : ∀ point, 0 < factor point) (hlimit : Tendsto factor (cocompact M) (𝓝 1)) :
    ∃ lower > (0 : ℝ), ∀ point, lower ≤ factor point := by
  have houtside : ∀ᶠ point in cocompact M, (1 / 2 : ℝ) < factor point :=
    hlimit.eventually (isOpen_Ioi.mem_nhds (by norm_num))
  obtain ⟨compactSet, hcompact, hbound⟩ := mem_cocompact.mp houtside
  obtain ⟨lower, hlower, hlowerBound⟩ := hcompact.exists_forall_le' hcontinuous.continuousOn
    (fun point _ => hpositive point)
  refine ⟨min lower (1 / 2), lt_min hlower (by norm_num), ?_⟩
  intro point
  by_cases hpoint : point ∈ compactSet
  · exact (min_le_left _ _).trans (hlowerBound point hpoint)
  · exact (min_le_right _ _).trans (hbound hpoint).le

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

namespace SmoothInitialData

theorem conformal_riemannianEDist_lower (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (lower : ℝ) (hlower : 0 < lower)
    (hbound : ∀ point, lower ≤ factor point) (source target : M) :
    data.riemannianEDist source target ≤ ENNReal.ofReal ((lower ^ 2)⁻¹) *
      (data.conformal factor hsmooth hpositive).riemannianEDist source target := by
  apply data.riemannianEDist_le_mul_of_tangentNorm_le
    (data.conformal factor hsmooth hpositive) ((lower ^ 2)⁻¹) (inv_pos.mpr (pow_pos hlower 2))
  intro point vector
  rw [data.conformal_tangentNorm]
  have hsquare : lower ^ 2 ≤ factor point ^ 2 := by
    nlinarith [hbound point, hpositive point]
  calc
    data.tangentNorm point vector = (lower ^ 2)⁻¹ * (lower ^ 2 * data.tangentNorm point vector) := by
      field_simp [hlower.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsquare (data.tangentNorm_nonneg point vector))
      (inv_nonneg.mpr (sq_nonneg _))

theorem conformal_riemannianEDist_upper (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (upper : ℝ) (hupper : 0 < upper)
    (hbound : ∀ point, factor point ≤ upper) (source target : M) :
    (data.conformal factor hsmooth hpositive).riemannianEDist source target ≤
      ENNReal.ofReal (upper ^ 2) * data.riemannianEDist source target := by
  apply (data.conformal factor hsmooth hpositive).riemannianEDist_le_mul_of_tangentNorm_le
    data (upper ^ 2) (pow_pos hupper 2)
  intro point vector
  rw [data.conformal_tangentNorm]
  apply mul_le_mul_of_nonneg_right _ (data.tangentNorm_nonneg point vector)
  nlinarith [hbound point, hpositive point]

variable [T2Space M]

theorem isComplete_conformal_of_lowerBound (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (lower : ℝ) (hlower : 0 < lower)
    (hbound : ∀ point, lower ≤ factor point) (hcomplete : data.IsComplete) :
    (data.conformal factor hsmooth hpositive).IsComplete :=
  data.isComplete_of_riemannianEDist_le (data.conformal factor hsmooth hpositive)
    ((lower ^ 2)⁻¹) (inv_pos.mpr (pow_pos hlower 2))
    (data.conformal_riemannianEDist_lower factor hsmooth hpositive lower hlower hbound) hcomplete

theorem isComplete_conformal_of_tendsto_one (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (hlimit : Tendsto factor (cocompact M) (𝓝 1))
    (hcomplete : data.IsComplete) : (data.conformal factor hsmooth hpositive).IsComplete := by
  obtain ⟨lower, hlower, hbound⟩ :=
    exists_positive_lowerBound_of_tendsto_one factor hsmooth.continuous hpositive hlimit
  exact data.isComplete_conformal_of_lowerBound factor hsmooth hpositive lower hlower hbound hcomplete

end SmoothInitialData

end

end JSPPenrose
