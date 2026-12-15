module

public import JSPPenrose.SurfaceRegionSide
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Regular defining functions which select the same local side have compatible
derivatives. Their metric unit gradients agree along the represented surface.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

theorem derivative_nonneg_of_same_nonpositive_side {first second : ℝ → ℝ}
    {firstDerivative secondDerivative : ℝ}
    (hfirst : HasDerivAt first firstDerivative 0) (hsecond : HasDerivAt second secondDerivative 0)
    (hfirstZero : first 0 = 0) (hsecondZero : second 0 = 0)
    (hpositive : 0 < firstDerivative)
    (hside : ∀ᶠ parameter in 𝓝 (0 : ℝ), first parameter ≤ 0 ↔ second parameter ≤ 0) :
    0 ≤ secondDerivative := by
  have hfirstSlope : Tendsto (fun parameter => parameter⁻¹ * first parameter)
      (𝓝[>] (0 : ℝ)) (𝓝 firstDerivative) := by
    simpa only [zero_add, hfirstZero, sub_zero, smul_eq_mul] using
      hfirst.tendsto_slope_zero_right
  have hsecondSlope : Tendsto (fun parameter => parameter⁻¹ * second parameter)
      (𝓝[>] (0 : ℝ)) (𝓝 secondDerivative) := by
    simpa only [zero_add, hsecondZero, sub_zero, smul_eq_mul] using
      hsecond.tendsto_slope_zero_right
  apply ge_of_tendsto hsecondSlope
  filter_upwards [hfirstSlope.eventually (isOpen_Ioi.mem_nhds hpositive),
    hside.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with parameter hslope hsame hparameter
  have hparameterPositive : 0 < parameter := hparameter
  have hfirstPositive : 0 < first parameter := by
    exact pos_of_mul_pos_right hslope (inv_nonneg.mpr hparameterPositive.le)
  have hsecondPositive : 0 < second parameter := by
    exact lt_of_not_ge fun hnonpositive => hfirstPositive.not_ge (hsame.mpr hnonpositive)
  exact mul_nonneg (inv_nonneg.mpr hparameterPositive.le) hsecondPositive.le

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

def chartRay (point : M) (vector : SpatialTangent point) (parameter : ℝ) : M :=
  (extChartAt (𝓡∂ 3) point).symm ((extChartAt (𝓡∂ 3) point) point + parameter •
    mvfderiv (I := 𝓡∂ 3) (extChartAt (𝓡∂ 3) point) point vector)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem chartRay_zero (point : M) (vector : SpatialTangent point) :
    chartRay point vector 0 = point := by
  change (extChartAt (𝓡∂ 3) point).symm ((extChartAt (𝓡∂ 3) point) point + 0 •
    mvfderiv (I := 𝓡∂ 3) (extChartAt (𝓡∂ 3) point) point vector) = point
  rw [zero_smul, add_zero]
  exact (extChartAt (𝓡∂ 3) point).left_inv (mem_extChartAt_source point)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem chartRay_continuousAt_zero (point : M) (vector : SpatialTangent point)
    (hinterior : (𝓡∂ 3).IsInteriorPoint point) : ContinuousAt (chartRay point vector) 0 := by
  have hinverse :=
    (contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓡∂ 3) (n := ∞) point).contMDiffAt
      (range_mem_nhds_isInteriorPoint hinterior)
  exact hinverse.continuousAt.comp_of_eq
    (show ContinuousAt (fun parameter : ℝ =>
      (extChartAt (𝓡∂ 3) point) point + parameter •
        mvfderiv (I := 𝓡∂ 3) (extChartAt (𝓡∂ 3) point) point vector) 0 from by fun_prop) (by simp)

theorem chartRay_comp_hasDerivAt {function : M → ℝ} (point : M)
    (vector : SpatialTangent point) (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function point) :
    HasDerivAt (function ∘ chartRay point vector)
      (mvfderiv (I := 𝓡∂ 3) function point vector) 0 := by
  let chart := extChartAt (𝓡∂ 3) point
  let coordinate := chart point
  let direction := mvfderiv (I := 𝓡∂ 3) chart point vector
  let tangentDirection := mfderiv (𝓡∂ 3) 𝓘(ℝ, SpatialPoint) chart point vector
  have hinversePoint : chart.symm coordinate = point := chart.left_inv (mem_extChartAt_source point)
  have hinverse : MDifferentiableAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm coordinate :=
    (mdifferentiableWithinAt_extChartAt_symm
      (chart.map_source (mem_extChartAt_source point))).mdifferentiableAt
        (range_mem_nhds_isInteriorPoint hinterior)
  have houter : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.symm coordinate) := by
    rwa [hinversePoint]
  have hcomposition : DifferentiableAt ℝ (function ∘ chart.symm) coordinate :=
    mdifferentiableAt_iff_differentiableAt.mp (houter.comp coordinate hinverse)
  have hchain := congrArg (fun derivative => derivative tangentDirection)
    (mvfderiv_comp coordinate houter hinverse)
  rw [mvfderiv_eq_fderiv] at hchain
  have hinverseVector : (mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm coordinate)
      tangentDirection = vector := by
    rw [← mfderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hinterior)]
    exact congrArg (fun derivative => derivative vector)
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡∂ 3)
        (mem_extChartAt_source point))
  have hvalue : fderiv ℝ (function ∘ chart.symm) coordinate direction =
      mvfderiv (I := 𝓡∂ 3) function point vector := by
    change fderiv ℝ (function ∘ chart.symm) coordinate direction =
      mvfderiv (I := 𝓡∂ 3) function (chart.symm coordinate)
        ((mfderiv 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) chart.symm coordinate) tangentDirection) at hchain
    rwa [hinverseVector, hinversePoint] at hchain
  have hline : HasDerivAt (fun parameter : ℝ => coordinate + parameter • direction) direction 0 := by
    simpa +instances only [one_smul, id_eq] using
      ((hasDerivAt_id (0 : ℝ)).smul_const direction).const_add coordinate
  have hresult := hcomposition.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [hvalue] at hresult
  exact hresult

theorem definingFunction_derivative_nonneg {first second : M → ℝ} (point : M)
    (vector : SpatialTangent point) (hinterior : (𝓡∂ 3).IsInteriorPoint point)
    (hfirst : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) first point)
    (hsecond : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) second point)
    (hfirstZero : first point = 0) (hsecondZero : second point = 0)
    (hpositive : 0 < mvfderiv (I := 𝓡∂ 3) first point vector)
    (hside : ∀ᶠ x in 𝓝 point, first x ≤ 0 ↔ second x ≤ 0) :
    0 ≤ mvfderiv (I := 𝓡∂ 3) second point vector := by
  apply derivative_nonneg_of_same_nonpositive_side
    (chartRay_comp_hasDerivAt point vector hinterior hfirst)
    (chartRay_comp_hasDerivAt point vector hinterior hsecond)
  · simpa only [Function.comp_apply, chartRay_zero] using hfirstZero
  · simpa only [Function.comp_apply, chartRay_zero] using hsecondZero
  · exact hpositive
  · have hcontinuous := chartRay_continuousAt_zero point vector hinterior
    change Tendsto _ _ (𝓝 (chartRay point vector 0)) at hcontinuous
    rw [chartRay_zero] at hcontinuous
    exact hcontinuous.eventually hside

end

end JSPPenrose

namespace JSPPenrose.EmbeddedSurface

noncomputable section

open Bundle Filter Manifold Set
open scoped Topology ContDiff Manifold

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [TopologicalSpace S] [ChartedSpace SurfacePoint S]
  [IsManifold (𝓡 2) ∞ S]

theorem unitGradient_eq_of_local_outward_functions (surface : EmbeddedSurface M S)
    (data : SmoothInitialData M) (region : Set M) (point : S)
    (hinterior : (𝓡∂ 3).IsInteriorPoint (surface.map point)) {first second : M → ℝ}
    (hfirst : ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ first x ∧ mvfderiv (I := 𝓡∂ 3) first x ≠ 0 ∧
      (x ∈ region ↔ first x ≤ 0) ∧ (x ∈ range surface.map ↔ first x = 0))
    (hsecond : ∀ᶠ x in 𝓝 (surface.map point),
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ second x ∧ mvfderiv (I := 𝓡∂ 3) second x ≠ 0 ∧
      (x ∈ region ↔ second x ≤ 0) ∧ (x ∈ range surface.map ↔ second x = 0)) :
    data.unitGradient first (surface.map point) = data.unitGradient second (surface.map point) := by
  have hpFirst := hfirst.self_of_nhds
  have hpSecond := hsecond.self_of_nhds
  have hfirstZero := hpFirst.2.2.2.mp (mem_range_self point)
  have hsecondZero := hpSecond.2.2.2.mp (mem_range_self point)
  have hfirstLevel : ∀ᶠ other in 𝓝 point, first (surface.map other) = first (surface.map point) := by
    filter_upwards [surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually hfirst]
      with other hother
    exact (hother.2.2.2.mp (mem_range_self other)).trans hfirstZero.symm
  have hsecondLevel : ∀ᶠ other in 𝓝 point, second (surface.map other) = second (surface.map point) := by
    filter_upwards [surface.smoothEmbedding.contMDiff.continuous.continuousAt.eventually hsecond]
      with other hother
    exact (hother.2.2.2.mp (mem_range_self other)).trans hsecondZero.symm
  apply surface.unitNormal_eq_of_nonneg_pairing data point
    (data.unitGradient_isUnitNormalAt surface point hpFirst.1 hpFirst.2.1 hfirstLevel)
    (data.unitGradient_isUnitNormalAt surface point hpSecond.1 hpSecond.2.1 hsecondLevel)
  rw [data.unitGradient_pairing]
  apply mul_nonneg (inv_nonneg.mpr (data.tangentNorm_nonneg _ _))
  apply definingFunction_derivative_nonneg (surface.map point)
    (data.unitGradient second (surface.map point)) hinterior
    (hpSecond.1.mdifferentiableAt (by simp)) (hpFirst.1.mdifferentiableAt (by simp))
    hsecondZero hfirstZero (data.unitGradient_derivative_pos hpSecond.2.1)
  filter_upwards [hfirst, hsecond] with x hxFirst hxSecond
  exact hxSecond.2.2.1.symm.trans hxFirst.2.2.1

end

end JSPPenrose.EmbeddedSurface
