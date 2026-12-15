module

public import JSPPenrose.GradientDecay
public import JSPPenrose.ConformalPerturbationArea

/-!
The metric gradient of a smooth scalar with first-order inverse-radius
decay tends to zero on the actual manifold. Its continuous norm therefore
has one finite global bound, including the compact part of the manifold.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.AsymptoticEnd

noncomputable section

open Filter Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [ConnectedSpace M]

theorem gradientNorm_tendsto_zero (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm)) :
    Tendsto (fun point => data.tangentNorm point (data.gradient function point))
      (cocompact M) (𝓝 0) := by
  apply (endChart.tendsto_cocompact_iff_coordinates data hdecay hcore
    (fun point => data.tangentNorm point (data.gradient function point)) 0).mpr
  obtain ⟨constant, _, radius, _, _, hbound⟩ :=
    endChart.exists_radius_gradientNorm_bound data function hsmooth hdecay hfunction
  apply squeeze_zero_norm'
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop radius]
      with point hpoint
    simpa only [Real.norm_of_nonneg (data.tangentNorm_nonneg _ _)] using hbound point hpoint
  · simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 2 by norm_num)).comp
        tendsto_norm_cocompact_atTop).const_mul constant

theorem exists_global_gradientNorm_bound (endChart : AsymptoticEnd M)
    (data : SmoothInitialData M) (hdecay : endChart.HasRequiredDecay data)
    (hcore : endChart.compactSet.Nonempty) (function : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ function)
    (hfunction : DerivativeDecay 1 1 (function ∘ endChart.chart.symm)) :
    ∃ bound > (0 : ℝ),
      ∀ point, data.tangentNorm point (data.gradient function point) ≤ bound :=
  exists_positive_upperBound_of_tendsto_zero
    (fun point => data.tangentNorm point (data.gradient function point))
    (data.gradientNorm_continuous function hsmooth)
    (endChart.gradientNorm_tendsto_zero data hdecay hcore function hsmooth hfunction)

end

end JSPPenrose.AsymptoticEnd
