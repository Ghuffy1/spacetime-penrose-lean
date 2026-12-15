module

public import JSPPenrose.AffineScalarDifferential

/-!
The conformal constraint identities give a quantitative lower bound for
the dominant-energy margin from a scalar differential inequality.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothInitialData

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem conformal_energyMargin_lowerBound (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M) :
    factor point * (data.intrinsicEnergyDensity point - Real.sqrt (data.intrinsicMomentumNormSq point)) -
        4 * (data.laplacian factor point +
          data.covectorNorm point (data.secondFundamentalForm point (data.gradient factor point))) ≤
      factor point ^ 5 * ((data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point -
        Real.sqrt ((data.conformal factor hsmooth hpositive).intrinsicMomentumNormSq point)) := by
  have htriangle := data.covectorNorm_add_le point (factor point • data.momentumCovector point)
    ((4 : ℝ) • data.secondFundamentalForm point (data.gradient factor point))
  rw [data.covectorNorm_smul, data.covectorNorm_smul, abs_of_pos (hpositive point),
    abs_of_pos (by norm_num : (0 : ℝ) < 4), ← data.sqrt_intrinsicMomentumNormSq] at htriangle
  simp only [mul_sub]
  rw [data.conformal_intrinsicEnergyDensity_weighted factor hsmooth hpositive,
    data.conformal_momentumNorm_weighted factor hsmooth hpositive]
  linarith

theorem conformal_dominantEnergy_of_laplacian_bound (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (hdominant : data.intrinsicDominantEnergyAt point)
    (hsource : data.laplacian factor point +
      data.covectorNorm point (data.secondFundamentalForm point (data.gradient factor point)) ≤ 0) :
    (data.conformal factor hsmooth hpositive).intrinsicDominantEnergyAt point := by
  have hbound := data.conformal_energyMargin_lowerBound factor hsmooth hpositive point
  have hmargin : 0 ≤ data.intrinsicEnergyDensity point - Real.sqrt (data.intrinsicMomentumNormSq point) :=
    sub_nonneg.mpr hdominant
  have hproduct := mul_nonneg (hpositive point).le hmargin
  have hpower := pow_pos (hpositive point) 5
  change Real.sqrt ((data.conformal factor hsmooth hpositive).intrinsicMomentumNormSq point) ≤
    (data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point
  nlinarith

theorem conformal_strictDominantEnergy_of_laplacian_bound (data : SmoothInitialData M) (factor : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ factor)
    (hpositive : ∀ point, 0 < factor point) (point : M)
    (hdominant : data.intrinsicDominantEnergyAt point)
    (hsource : data.laplacian factor point +
      data.covectorNorm point (data.secondFundamentalForm point (data.gradient factor point)) < 0) :
    Real.sqrt ((data.conformal factor hsmooth hpositive).intrinsicMomentumNormSq point) <
      (data.conformal factor hsmooth hpositive).intrinsicEnergyDensity point := by
  have hbound := data.conformal_energyMargin_lowerBound factor hsmooth hpositive point
  have hmargin : 0 ≤ data.intrinsicEnergyDensity point - Real.sqrt (data.intrinsicMomentumNormSq point) :=
    sub_nonneg.mpr hdominant
  have hproduct := mul_nonneg (hpositive point).le hmargin
  have hpower := pow_pos (hpositive point) 5
  nlinarith

end

end JSPPenrose.SmoothInitialData
