module

public import JSPPenrose.IntrinsicProfileFlux
public import JSPPenrose.CapillaryIntrinsicTrace
public import JSPPenrose.CoupledCoordinateFrame
public import JSPPenrose.CoordinateLaplacian
public import JSPPenrose.LocalHessianDerivativeLimit

/-! The original intrinsic trace agrees with the coordinate coupled trace. -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose.SmoothCoordinateChart

noncomputable section

open Bundle Filter Manifold Set
open scoped BigOperators ContDiff Manifold Topology RealInnerProductSpace
open CoupledWarp

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

theorem capillary_height_eq_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) function (chart.chart.symm point)) :
    CapillaryTrace.height data prescribed function scale hscale (chart.chart.symm point) =
      profileHeight scale hscale (prescribed (chart.chart.symm point),
        positiveMatrixFrame ((chart.metricInCoordinates data point)⁻¹)
          (gradient (function ∘ chart.chart.symm) point)) := by
  have hnorm := chart.gradientNorm_sq_eq_coordinate_inner_at data function hpoint hfunction
  have hsquare := positiveMatrixFrame_norm_sq ((chart.metricInCoordinates data point)⁻¹)
    (chart.metricInCoordinates_posDef data hpoint).inv.posSemidef
    (gradient (function ∘ chart.chart.symm) point)
  have hslope : CapillaryTrace.slopeNormSq data function (chart.chart.symm point) =
      ‖positiveMatrixFrame ((chart.metricInCoordinates data point)⁻¹)
        (gradient (function ∘ chart.chart.symm) point)‖ ^ 2 := by
    rw [hsquare]
    simpa only [CapillaryTrace.slopeNormSq, ← data.tangentNorm_sq, coordinatePrincipal,
      real_inner_comm] using hnorm
  unfold CapillaryTrace.height
  rw [hslope, Real.sqrt_sq (norm_nonneg _), profileHeight_norm]

theorem capillary_trace_eq_chart
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (prescribed function : M → ℝ) (scale : ℝ) (hscale : 0 < scale)
    {point : SpatialPoint} (hpoint : point ∈ chart.chart.target)
    (hfunction : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 function (chart.chart.symm point)) :
    CapillaryTrace.traceValue data prescribed function scale hscale (chart.chart.symm point) =
      let base := chart.metricInCoordinates data
      let scalar := function ∘ chart.chart.symm
      let height := fun other => profileHeight scale hscale (prescribed (chart.chart.symm other),
        positiveMatrixFrame ((base other)⁻¹) (gradient scalar other))
      ∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second *
        (chart.tensorInCoordinates data point first second +
          coordinateFluxWeight base (profileLapse scale) height scalar point *
            coordinateHessian base scalar point first second) := by
  let base := chart.metricInCoordinates data
  let scalar := function ∘ chart.chart.symm
  let height := fun other => profileHeight scale hscale (prescribed (chart.chart.symm other),
    positiveMatrixFrame ((base other)⁻¹) (gradient scalar other))
  let tensor := CapillaryTrace.sumTensor data prescribed function scale hscale
  have hheight := chart.capillary_height_eq_chart data prescribed function scale hscale
    hpoint (hfunction.mdifferentiableAt (by simp))
  have hnorm : CapillaryTrace.slopeNormSq data function (chart.chart.symm point) =
      WarpedGraph.gradientPairing base scalar scalar point := by
    rw [CapillaryTrace.slopeNormSq, ← data.tangentNorm_sq]
    calc
      _ = inner ℝ (coordinatePrincipal base point (gradient scalar point)) (gradient scalar point) :=
        chart.gradientNorm_sq_eq_coordinate_inner_at data function hpoint
          (hfunction.mdifferentiableAt (by simp))
      _ = ‖positiveMatrixFrame ((base point)⁻¹) (gradient scalar point)‖ ^ 2 := by
        rw [positiveMatrixFrame_norm_sq _ (chart.metricInCoordinates_posDef data hpoint).inv.posSemidef]
        exact real_inner_comm _ _
      _ = _ := frame_coordinate_norm_sq base scalar (chart.metricInCoordinates_posDef data hpoint)
  have hweight : CapillaryTrace.fluxWeight data prescribed function scale hscale
      (chart.chart.symm point) = coordinateFluxWeight base (profileLapse scale) height scalar point := by
    simp only [CapillaryTrace.fluxWeight, coordinateFluxWeight, hheight, hnorm, height, base, scalar]
  have hcorrection : CapillaryTrace.correction data prescribed function scale hscale
      (chart.chart.symm point) =
      ((logarithmicSlope (profileLapse scale) (height point) + 4) /
        normSquareResponse (profileLapse scale) (height point)
          (WarpedGraph.gradientPairing base scalar scalar point)) *
            coordinateFluxWeight base (profileLapse scale) height scalar point ^ 2 := by
    simp only [CapillaryTrace.correction, hheight, hnorm, coordinateFluxWeight,
      logarithmicSlope_profileLapse, height, base, scalar]
  have hentry (first second : SpatialIndex) :
      tensor (chart.chart.symm point)
        (chart.coordinateVector first (chart.chart.symm point))
        (chart.coordinateVector second (chart.chart.symm point)) =
      chart.tensorInCoordinates data point first second +
        coordinateFluxWeight base (profileLapse scale) height scalar point *
          coordinateHessian base scalar point first second := by
    simp only [tensor, CapillaryTrace.sumTensor, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, hweight,
      chart.hessianTensor_eq_coordinates_of_contMDiffAt_two data function first second hpoint hfunction]
    rw [show data.secondFundamentalForm (chart.chart.symm point)
      (chart.coordinateVector first (chart.chart.symm point))
      (chart.coordinateVector second (chart.chart.symm point)) =
        chart.tensorInCoordinates data point first second by
      simp only [tensorInCoordinates, chart.coordinateVector_in_chart first hpoint,
        chart.coordinateVector_in_chart second hpoint]]
  have htrace : data.intrinsicTrace tensor (chart.chart.symm point) =
      ∑ first, ∑ second, (base point)⁻¹ first second *
        (chart.tensorInCoordinates data point first second +
          coordinateFluxWeight base (profileLapse scale) height scalar point *
            coordinateHessian base scalar point first second) := by
    rw [chart.intrinsicTrace_eq_coordinates data tensor hpoint]
    simp only [tensorTrace, tensorComponents, ← chart.coordinateVector_in_chart _ hpoint, hentry, base]
  have hquadratic : tensor (chart.chart.symm point)
      (data.gradient function (chart.chart.symm point)) (data.gradient function (chart.chart.symm point)) =
      ∑ first, ∑ second, coordinateGradient base scalar point first * coordinateGradient base scalar point second *
        (chart.tensorInCoordinates data point first second +
          coordinateFluxWeight base (profileLapse scale) height scalar point *
            coordinateHessian base scalar point first second) := by
    rw [chart.gradient_eq_coordinates_at data function hpoint (hfunction.mdifferentiableAt (by norm_num))]
    simp only [map_sum, ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply,
      smul_eq_mul, Finset.mul_sum, hentry]
    rw [Finset.sum_comm]
    dsimp only [base, scalar]
    apply Finset.sum_congr rfl
    intro first _
    apply Finset.sum_congr rfl
    intro second _
    ring
  rw [CapillaryTrace.traceValue_eq_sumTensor, htrace, hquadratic, hcorrection]
  change _ = ∑ first, ∑ second, coordinateCoupledPrincipal base (profileLapse scale) height scalar point first second * _
  simp only [coordinateCoupledPrincipal, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro first _
  apply Finset.sum_congr rfl
  intro second _
  ring

end

end JSPPenrose.SmoothCoordinateChart
