module

public import JSPPenrose.MetricProfilePrincipal
public import JSPPenrose.PositiveMatrixFrame
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Bounded slopes give a positive ellipticity constant independent of nonnegative viscosity. -/

@[expose] public section

namespace JSPPenrose.CoupledWarp

noncomputable section

open Filter Metric Set
open scoped Topology NNReal RealInnerProductSpace Matrix.Norms.Elementwise

theorem gradient_norm_le_of_ball_lipschitz
    (center : SpatialPoint) (radius : ℝ) (scalar : SpatialPoint → ℝ)
    (constant : ℝ≥0) (hlipschitz : LipschitzOnWith constant scalar (closedBall center radius))
    {point : SpatialPoint} (hpoint : point ∈ ball center radius) :
    ‖gradient scalar point‖ ≤ constant := by
  change ‖(InnerProductSpace.toDual ℝ SpatialPoint).symm (fderiv ℝ scalar point)‖ ≤ constant
  rw [(InnerProductSpace.toDual ℝ SpatialPoint).symm.norm_map]
  exact norm_fderiv_le_of_lipschitzOn ℝ (isOpen_ball.mem_nhds hpoint)
    (hlipschitz.mono ball_subset_closedBall)

theorem exists_metric_profile_bounded_slope_ellipticity
    (matrix : SpatialPoint → CovariantTensor)
    (density prescribed : SpatialPoint → ℝ)
    (hmatrix : Continuous matrix) (hdensity : Continuous density) (hprescribed : Continuous prescribed)
    (hsemidefinite : ∀ point, (matrix point).PosSemidef)
    (region : Set SpatialPoint) (hcompact : IsCompact region) (hnonempty : region.Nonempty)
    (hpositive : ∀ point ∈ region, (matrix point).PosDef)
    (hdensityPositive : ∀ point ∈ region, 0 < density point)
    (scale : ℝ) (hscale : 0 < scale)
    (slopeBound : ℝ) (hslopeBound : 0 ≤ slopeBound) :
    ∃ ellipticity > (0 : ℝ), ∀ viscosity : ℝ, 0 ≤ viscosity →
      ∀ point ∈ region, ∀ slope : SpatialPoint, ‖slope‖ ≤ slopeBound →
        ∀ vector : SpatialPoint,
          ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector
            (fderiv ℝ (metricViscousProfileFlux scale hscale
              (fun other => positiveMatrixFrame (matrix other)) density prescribed viscosity point)
              slope vector) := by
  classical
  let frame := fun point => positiveMatrixFrame (matrix point)
  have hframe : Continuous frame := positiveMatrixFrame_continuous matrix hmatrix hsemidefinite
  have hmatrixMap : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
    (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hmatrixSymmetric : ∀ point ∈ region,
      (Elliptic.matrixCLM (matrix point) : SpatialPoint →ₗ[ℝ] SpatialPoint).IsSymmetric := by
    intro point hpoint
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (hpositive point hpoint).isHermitian
  have hmatrixPositive : ∀ point ∈ region, ∀ vector : SpatialPoint, vector ≠ 0 →
      0 < inner ℝ (Elliptic.matrixCLM (matrix point) vector) vector := by
    intro point hpoint vector hvector
    rw [real_inner_comm, Elliptic.matrixCLM, Matrix.inner_toEuclideanCLM]
    apply (hpositive point hpoint).dotProduct_mulVec_pos
    intro hzero
    apply hvector
    ext index
    exact congrFun hzero index
  obtain ⟨matrixLower, hmatrixLower, helliptic⟩ := Elliptic.exists_uniformlyElliptic_on_compact
    (fun point => Elliptic.matrixCLM (matrix point)) region hcompact hnonempty
    (hmatrixMap.comp_continuousOn hmatrix.continuousOn) hmatrixSymmetric hmatrixPositive
  let height : SpatialPoint × SpatialPoint → ℝ := fun pair =>
    profileHeight scale hscale (prescribed pair.1, frame pair.1 pair.2)
  let slope : SpatialPoint × SpatialPoint → SpatialPoint := fun pair => frame pair.1 pair.2
  have hslope : Continuous slope := (hframe.comp continuous_fst).clm_apply continuous_snd
  have hheight : Continuous height := (profileHeight_contDiff scale hscale).continuous.comp
    ((hprescribed.comp continuous_fst).prodMk hslope)
  have hlapse : Continuous (fun pair => profileLapse scale (height pair)) :=
    (profileLapse_contDiff scale).continuous.comp hheight
  have hlog : Continuous (fun pair => logarithmicSlope (profileLapse scale) (height pair)) := by
    simpa only [logarithmicSlope_profileLapse, Function.comp_def] using
      (profileSlope_contDiff scale).continuous.comp hheight
  have hdenominator : Continuous (fun pair =>
      heightDenominator (profileLapse scale) (height pair) (slope pair)) :=
    continuous_const.add ((hlapse.pow 2).mul (hslope.norm.pow 2))
  have hresponse : Continuous (fun pair =>
      heightResponse (profileLapse scale) (height pair) (slope pair)) :=
    continuous_const.add (hlog.mul (continuous_const.sub
      (hdenominator.inv₀ (fun pair => (heightDenominator_pos _ _ _).ne'))))
  have hweight : Continuous (fun pair =>
      fluxWeight (profileLapse scale) (height pair) (slope pair)) :=
    hlapse.div hdenominator.sqrt
      (fun pair => (Real.sqrt_pos.mpr (heightDenominator_pos _ _ _)).ne')
  have haxial : Continuous (fun pair =>
      axialCoefficient (profileLapse scale) (height pair) (slope pair)) :=
    continuous_const.div (hdenominator.mul hresponse)
      (fun pair => mul_ne_zero (heightDenominator_pos _ _ _).ne'
        (heightResponse_pos _ (profileLapse_pos scale) (profileLapse_monotone hscale.le) _ _).ne')
  let coefficient : SpatialPoint × SpatialPoint → ℝ := fun pair =>
    density pair.1 * fluxWeight (profileLapse scale) (height pair) (slope pair) *
      axialCoefficient (profileLapse scale) (height pair) (slope pair)
  have hcoefficient : Continuous coefficient :=
    ((hdensity.comp continuous_fst).mul hweight).mul haxial
  have hproductNonempty : (region ×ˢ closedBall (0 : SpatialPoint) slopeBound).Nonempty :=
    hnonempty.prod ⟨0, mem_closedBall_self hslopeBound⟩
  obtain ⟨minimum, hminimum, hminimal⟩ :=
    (hcompact.prod (isCompact_closedBall (0 : SpatialPoint) slopeBound)).exists_isMinOn
      hproductNonempty hcoefficient.continuousOn
  have hminimumPositive : 0 < coefficient minimum :=
    mul_pos (mul_pos (hdensityPositive minimum.1 hminimum.1)
      (fluxWeight_pos (profileLapse scale) (profileLapse_pos scale) _ _))
      (axialCoefficient_pos (profileLapse scale) (profileLapse_pos scale)
        (profileLapse_monotone hscale.le) _ _)
  refine ⟨coefficient minimum * matrixLower, mul_pos hminimumPositive hmatrixLower, ?_⟩
  intro viscosity hviscosity point hpoint covector hcovector vector
  have hminimumBound : coefficient minimum ≤ coefficient (point, covector) :=
    hminimal ⟨hpoint, by simpa only [mem_closedBall, dist_zero_right] using hcovector⟩
  have hframeLower : matrixLower * ‖vector‖ ^ 2 ≤ ‖frame point vector‖ ^ 2 := by
    rw [positiveMatrixFrame_norm_sq (matrix point) (hsemidefinite point)]
    simpa only [real_inner_comm] using helliptic.coercive point hpoint vector
  have hweightPositive := fluxWeight_pos (profileLapse scale) (profileLapse_pos scale)
    (height (point, covector)) (slope (point, covector))
  have hprincipal := (coupledPrincipal_quadratic_bounds (profileLapse scale)
    (profileLapse_pos scale) (profileLapse_monotone hscale.le)
    (height (point, covector)) (slope (point, covector)) (frame point vector)).1
  have hnonlinear := mul_le_mul_of_nonneg_left hprincipal hweightPositive.le
  have htotal := mul_le_mul_of_nonneg_left
    (hnonlinear.trans (le_add_of_nonneg_right (mul_nonneg hviscosity (sq_nonneg ‖frame point vector‖))))
    (hdensityPositive point hpoint).le
  rw [(hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed
    viscosity point covector).fderiv]
  calc
    (coefficient minimum * matrixLower) * ‖vector‖ ^ 2 =
        coefficient minimum * (matrixLower * ‖vector‖ ^ 2) := by ring
    _ ≤ coefficient minimum * ‖frame point vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hframeLower hminimumPositive.le
    _ ≤ coefficient (point, covector) * ‖frame point vector‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hminimumBound (sq_nonneg _)
    _ = density point * (fluxWeight (profileLapse scale) (height (point, covector))
        (slope (point, covector)) * (axialCoefficient (profileLapse scale)
          (height (point, covector)) (slope (point, covector)) * ‖frame point vector‖ ^ 2)) := by
      dsimp only [coefficient]
      ring
    _ ≤ density point * (fluxWeight (profileLapse scale) (height (point, covector))
        (slope (point, covector)) * inner ℝ (frame point vector)
          (coupledPrincipal (profileLapse scale) (height (point, covector))
            (slope (point, covector)) (frame point vector)) + viscosity * ‖frame point vector‖ ^ 2) := htotal
    _ = inner ℝ vector
        (metricProfileSlopeDerivative scale hscale frame density prescribed viscosity point covector vector) := by
      simp only [metricProfileSlopeDerivative, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, inner_add_right,
        real_inner_self_eq_norm_sq, height, slope]

theorem metric_profile_strong_monotonicity_on_bounded_slopes
    (scale : ℝ) (hscale : 0 < scale)
    (frame : SpatialPoint → SpatialPoint →L[ℝ] SpatialPoint)
    (density prescribed : SpatialPoint → ℝ) (viscosity : ℝ)
    (point : SpatialPoint) (slopeBound ellipticity : ℝ)
    (hderivative : ∀ slope : SpatialPoint, ‖slope‖ ≤ slopeBound → ∀ vector : SpatialPoint,
      ellipticity * ‖vector‖ ^ 2 ≤ inner ℝ vector
        (fderiv ℝ (metricViscousProfileFlux scale hscale frame density prescribed viscosity point)
          slope vector))
    (first second : SpatialPoint) (hfirst : ‖first‖ ≤ slopeBound) (hsecond : ‖second‖ ≤ slopeBound) :
    ellipticity * ‖first - second‖ ^ 2 ≤ inner ℝ
      (metricViscousProfileFlux scale hscale frame density prescribed viscosity point first -
        metricViscousProfileFlux scale hscale frame density prescribed viscosity point second)
      (first - second) := by
  let flux := metricViscousProfileFlux scale hscale frame density prescribed viscosity point
  let direction := first - second
  let path : ℝ → SpatialPoint := fun time => second + time • direction
  let pairing : ℝ → ℝ := fun time => inner ℝ (flux (path time)) direction
  have hpath (time : ℝ) : HasDerivAt path direction time := by
    simpa only [path, id_eq, one_smul] using
      ((hasDerivAt_id time).smul_const direction).const_add second
  have hpairing (time : ℝ) : HasDerivAt pairing
      (inner ℝ (fderiv ℝ flux (path time) direction) direction) time := by
    have hflux := hasFDerivAt_metricViscousProfileFlux scale hscale frame density prescribed
      viscosity point (path time)
    have hchain := hflux.comp_hasDerivAt time (hpath time)
    simpa only [pairing, flux, Function.comp_def, hflux.fderiv, inner_zero_right, zero_add] using
      hchain.inner ℝ (hasDerivAt_const time direction)
  have hpathBound {time : ℝ} (htime : time ∈ Icc (0 : ℝ) 1) : ‖path time‖ ≤ slopeBound := by
    have hfirstBall : first ∈ closedBall (0 : SpatialPoint) slopeBound := by
      simpa only [mem_closedBall, dist_zero_right] using hfirst
    have hsecondBall : second ∈ closedBall (0 : SpatialPoint) slopeBound := by
      simpa only [mem_closedBall, dist_zero_right] using hsecond
    have hmem := (convex_closedBall (0 : SpatialPoint) slopeBound).add_smul_sub_mem
      hsecondBall hfirstBall htime
    simpa only [path, direction, mem_closedBall, dist_zero_right] using hmem
  have hcomparison := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun time _ => (hpairing time).continuousAt.continuousWithinAt)
    (fun time _ => (hpairing time).differentiableAt.differentiableWithinAt)
    (C := ellipticity * ‖direction‖ ^ 2)
    (fun time htime => by
      rw [(hpairing time).deriv, real_inner_comm]
      exact hderivative (path time) (hpathBound (interior_subset htime)) direction)
    0 (by simp) 1 (by simp) (by norm_num)
  have hzero : path 0 = second := by simp only [path, zero_smul, add_zero]
  have hone : path 1 = first := by
    simp only [path, direction, one_smul]
    abel
  simpa only [pairing, hzero, hone, flux, direction, sub_zero, mul_one, inner_sub_left]
    using hcomparison

end

end JSPPenrose.CoupledWarp
