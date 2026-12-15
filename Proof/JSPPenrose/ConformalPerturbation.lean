module

public import JSPPenrose.ConformalEnergyMargin

/-!
The family with conformal factor 1 + s * phi for s nonnegative. Its
dominant-energy estimates use an explicit scalar source inequality.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Manifold
open scoped Topology ContDiff Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem affineConformalFactor_smooth (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction) (parameter : ℝ) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (fun point => 1 + parameter * direction point) :=
  contMDiff_const.add (contMDiff_const.mul hsmooth)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem affineConformalFactor_one_le (direction : M → ℝ)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (point : M) : 1 ≤ 1 + parameter * direction point := by
  nlinarith [hnonnegative point]

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
theorem affineConformalFactor_pos (direction : M → ℝ)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (point : M) : 0 < 1 + parameter * direction point :=
  lt_of_lt_of_le (by norm_num) (affineConformalFactor_one_le direction hnonnegative parameter hparameter point)

namespace SmoothInitialData

def conformalPerturbation (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter) :
    SmoothInitialData M :=
  data.conformal (fun point => 1 + parameter * direction point)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter)

theorem conformalPerturbation_source (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (parameter : ℝ) (hparameter : 0 ≤ parameter) (point : M) :
    data.laplacian (fun x => 1 + parameter * direction x) point +
        data.covectorNorm point (data.secondFundamentalForm point
          (data.gradient (fun x => 1 + parameter * direction x) point)) =
      parameter * (data.laplacian direction point +
        data.covectorNorm point (data.secondFundamentalForm point (data.gradient direction point))) := by
  rw [data.laplacian_affine direction hsmooth 1 parameter point,
    data.gradient_affine (hsmooth.mdifferentiableAt (by simp)) 1 parameter,
    map_smul, data.covectorNorm_smul, abs_of_nonneg hparameter]
  ring

theorem conformalPerturbation_energyMargin_bound (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (point : M) :
    (1 + parameter * direction point) *
          (data.intrinsicEnergyDensity point - Real.sqrt (data.intrinsicMomentumNormSq point)) -
        4 * parameter * (data.laplacian direction point +
          data.covectorNorm point (data.secondFundamentalForm point (data.gradient direction point))) ≤
      (1 + parameter * direction point) ^ 5 *
        ((data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).intrinsicEnergyDensity point -
          Real.sqrt ((data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).intrinsicMomentumNormSq point)) := by
  have h := data.conformal_energyMargin_lowerBound (fun x => 1 + parameter * direction x)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) point
  rw [data.conformalPerturbation_source direction hsmooth parameter hparameter point] at h
  simpa only [conformalPerturbation, mul_assoc] using h

theorem conformalPerturbation_dominantEnergy (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (hdominant : data.SatisfiesDominantEnergyCondition)
    (hsource : ∀ point, data.laplacian direction point +
      data.covectorNorm point (data.secondFundamentalForm point (data.gradient direction point)) ≤ 0) :
    (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).SatisfiesDominantEnergyCondition := by
  intro point
  apply data.conformal_dominantEnergy_of_laplacian_bound
    (fun x => 1 + parameter * direction x)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) point (hdominant point)
  rw [data.conformalPerturbation_source direction hsmooth parameter hparameter point]
  exact mul_nonpos_of_nonneg_of_nonpos hparameter (hsource point)

theorem conformalPerturbation_strictDominantEnergy (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 < parameter)
    (hdominant : data.SatisfiesDominantEnergyCondition)
    (hsource : ∀ point, data.laplacian direction point +
      data.covectorNorm point (data.secondFundamentalForm point (data.gradient direction point)) < 0)
    (point : M) :
    Real.sqrt ((data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter.le).intrinsicMomentumNormSq point) <
      (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter.le).intrinsicEnergyDensity point := by
  apply data.conformal_strictDominantEnergy_of_laplacian_bound
    (fun x => 1 + parameter * direction x)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter.le) point (hdominant point)
  rw [data.conformalPerturbation_source direction hsmooth parameter hparameter.le point]
  exact mul_neg_of_pos_of_neg hparameter (hsource point)

variable [T2Space M]

theorem isComplete_conformalPerturbation (data : SmoothInitialData M) (direction : M → ℝ)
    (hsmooth : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ direction)
    (hnonnegative : ∀ point, 0 ≤ direction point) (parameter : ℝ) (hparameter : 0 ≤ parameter)
    (hcomplete : data.IsComplete) :
    (data.conformalPerturbation direction hsmooth hnonnegative parameter hparameter).IsComplete :=
  data.isComplete_conformal_of_lowerBound (fun x => 1 + parameter * direction x)
    (affineConformalFactor_smooth direction hsmooth parameter)
    (affineConformalFactor_pos direction hnonnegative parameter hparameter) 1 (by norm_num)
    (affineConformalFactor_one_le direction hnonnegative parameter hparameter) hcomplete

end SmoothInitialData

end

end JSPPenrose
