module

public import JSPPenrose.IntrinsicScalarEnergy
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
The value of every completed intrinsic function is zero outside the
closure of the generator domain. Restriction is a bounded linear map,
so the support statement passes from generators by density.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

open Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold ENNReal

namespace JSPPenrose.ManifoldMixedGraph.IntrinsicH1

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

local instance intrinsicValueSupportMeasurableSpace : MeasurableSpace M := borel M
local instance intrinsicValueSupportBorelSpace : BorelSpace M := ⟨rfl⟩

theorem valueMap_zero_off_closure
    {domain : Set M} (data : SmoothInitialData M) (hcompact : IsCompact (closure domain))
    (function : IntrinsicH1 data domain hcompact) :
    ∀ᵐ point ∂data.volume, point ∉ closure domain → valueMap data hcompact function point = 0 := by
  let restriction : Lp ℝ 2 data.volume →L[ℝ] Lp ℝ 2 (data.volume.restrict (closure domain)ᶜ) :=
    Lp.LpToLpOfMeasureLeSMul (show (1 : ℝ≥0∞) ≠ ⊤ by norm_num)
      (show data.volume.restrict (closure domain)ᶜ ≤ (1 : ℝ≥0∞) • data.volume by
        simpa only [one_smul] using Measure.restrict_le_self)
  have hrestriction (value : Lp ℝ 2 data.volume) :
      (restriction value : M → ℝ) =ᵐ[data.volume.restrict (closure domain)ᶜ] value :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ value
  have hzero : restriction (valueMap data hcompact function) = 0 := by
    refine UniformSpace.Completion.induction_on function
      (isClosed_eq (restriction.continuous.comp (valueMap data hcompact).continuous)
        continuous_const) ?_
    intro generator
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    have hvalue : (valueMap data hcompact generator : M → ℝ)
        =ᵐ[data.volume] (EnergyGenerator.toSmooth data hcompact generator : M → ℝ) := by
      rw [valueMap_coe]
      exact EnergyGenerator.valueLp_ae data hcompact generator
    filter_upwards [hrestriction (valueMap data hcompact generator),
      ae_restrict_of_ae hvalue, ae_restrict_mem isClosed_closure.measurableSet.compl]
      with point hrestrict hgenerator hpoint
    change restriction (valueMap data hcompact generator) point = 0
    rw [hrestrict, hgenerator]
    have hnear := generator_zero_near_artificial_boundary
      (EnergyGenerator.toSmooth data hcompact generator)
      (fun hmember => hpoint (subset_closure hmember))
    exact hnear.self_of_nhds
  have hvanish : (valueMap data hcompact function : M → ℝ)
      =ᵐ[data.volume.restrict (closure domain)ᶜ] (0 : M → ℝ) :=
    (hrestriction (valueMap data hcompact function)).symm.trans
      (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
  exact (ae_restrict_iff' isClosed_closure.measurableSet.compl).mp hvanish

end JSPPenrose.ManifoldMixedGraph.IntrinsicH1
