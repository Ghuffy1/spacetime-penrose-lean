module

public import JSPPenrose.WeakScalarEquationLimit
public import JSPPenrose.LiftedExhaustionC1
public import JSPPenrose.ScalarSourceUniformConvergence

/-!
Uniform coordinate first derivatives pass the actual density-weighted
scalar equation to a C1 limit. The coefficient and source retain their
geometric definitions in every interior coordinate patch.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace JSPPenrose

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped Topology ContDiff Manifold RealInnerProductSpace Matrix.Norms.Elementwise
open EllipticPdes.Sobolev EllipticPdes.Regularity

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

theorem SmoothCoordinateChart.scaledCoordinateSource_continuousOn_of_C1
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (function drift regularizer forcing : M → ℝ) (scale : ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (region : Set SpatialPoint) (hregion : IsOpen region) (htarget : region ⊆ chart.chart.target)
    (hfunction : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 function) :
    ContinuousOn (chart.scaledCoordinateSource data function drift regularizer forcing scale) region := by
  let metric := chart.metricInCoordinates data
  let coordinate := function ∘ chart.chart.symm
  have hcoordinate : ContDiffOn ℝ 1 coordinate region := by
    intro point hpoint
    have hinverse : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1 chart.chart.symm point :=
      (chart.inverse_smooth.contMDiffAt
        (chart.chart.open_target.mem_nhds (htarget hpoint))).of_le (by simp)
    have hcomposition := (hfunction.contMDiffAt (x := chart.chart.symm point)).comp point hinverse
    exact hcomposition.contDiffAt.contDiffWithinAt
  have hgradient : ContinuousOn (gradient coordinate) region := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ SpatialPoint).symm.continuous.comp_continuousOn
      (hcoordinate.continuousOn_fderiv_of_isOpen hregion le_rfl)
  have hprincipal : ContinuousOn (coordinatePrincipal metric) region := by
    have hinverse : ContinuousOn (fun point => (metric point)⁻¹) region := by
      intro point hpoint
      exact (contDiffAt_tensor_inverse (chart.metricInCoordinates_contDiffAt data (htarget hpoint))
        (chart.metricInCoordinates_posDef data (htarget hpoint)).det_pos.ne').continuousAt.continuousWithinAt
    have hmatrix : Continuous (Elliptic.matrixCLM : CovariantTensor → SpatialPoint →L[ℝ] SpatialPoint) :=
      (Matrix.toEuclideanCLM (n := SpatialIndex) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
    exact hmatrix.comp_continuousOn hinverse
  have hinner : ContinuousOn
      (fun point => inner ℝ (coordinatePrincipal metric point (gradient coordinate point))
        (gradient coordinate point)) region :=
    (hprincipal.clm_apply hgradient).inner hgradient
  have hregularizerCoordinate : ContinuousOn
      (fun point => scale * regularizer (chart.chart.symm point)) region :=
    continuousOn_const.mul (hregularizer.continuousOn.comp
      (chart.chart.continuousOn_symm.mono htarget) (fun _ _ => mem_univ _))
  have hforcingCoordinate : ContinuousOn
      (fun point => scale * forcing (chart.chart.symm point)) region :=
    continuousOn_const.mul (hforcing.continuousOn.comp
      (chart.chart.continuousOn_symm.mono htarget) (fun _ _ => mem_univ _))
  have hdriftCoordinate : ContinuousOn (fun point => drift (chart.chart.symm point)) region :=
    hdrift.continuousOn.comp (chart.chart.continuousOn_symm.mono htarget) (fun _ _ => mem_univ _)
  have hdensity : ContinuousOn (fun point => Real.sqrt (metric point).det) region := by
    intro point hpoint
    exact ((contDiffAt_tensor_det (fun i j =>
      (tensorEntryMap i j).contDiff.contDiffAt.comp point
        (chart.metricInCoordinates_contDiffAt data (htarget hpoint)))).continuousAt.sqrt).continuousWithinAt
  apply (hdensity.mul ((hdriftCoordinate.mul (hinner.add (hregularizerCoordinate.pow 2)).sqrt).add
    hforcingCoordinate)).congr
  intro point hpoint
  have hidentity := chart.gradientNorm_sq_eq_coordinate_inner_at data function (htarget hpoint)
    (hfunction.mdifferentiableAt one_ne_zero)
  simp only [SmoothCoordinateChart.scaledCoordinateSource, SmoothInitialData.regularizedLaplacianSource,
    SmoothInitialData.regularizedGradientNorm, hidentity]
  rfl

theorem SmoothCoordinateChart.regularized_localWeakSol_of_C1_limit
    (chart : SmoothCoordinateChart M) (data : SmoothInitialData M)
    (region compact : Set SpatialPoint) (hregion : IsOpen region) (hcompact : IsCompact compact)
    (hsubset : region ⊆ compact) (htarget : compact ⊆ chart.chart.target)
    (sequence : ℕ → M → ℝ) (limit : M → ℝ)
    (drift regularizer forcing : M → ℝ)
    (hdrift : Continuous drift) (hregularizer : Continuous regularizer) (hforcing : Continuous forcing)
    (scales : ℕ → ℝ) (limitScale : ℝ) (hscales : Tendsto scales atTop (𝓝 limitScale))
    (hsequence : ∀ᶠ index in atTop, ContDiffOn ℝ 1 (sequence index ∘ chart.chart.symm) region)
    (hsequenceIntrinsic : ∀ᶠ index in atTop, ∀ point ∈ compact,
      ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ) 2 (sequence index) (chart.chart.symm point))
    (hlimit : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) 1 limit)
    (hderivatives : TendstoUniformlyOn
      (fun index => fderivWithin ℝ (sequence index ∘ chart.chart.symm) compact)
      (fderivWithin ℝ (limit ∘ chart.chart.symm) compact) atTop compact)
    (hneighborhood : ∀ point ∈ region, compact ∈ 𝓝 point)
    (hequation : ∀ᶠ index in atTop,
      LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
        (fun _ _ => 0) (fun _ => 0)
        (chart.scaledCoordinateSource data (sequence index) drift regularizer forcing (scales index))
        (sequence index ∘ chart.chart.symm)
        (fun direction => partialD direction (sequence index ∘ chart.chart.symm))) :
    LocalWeakSol region (weightedInverseMetric (chart.metricInCoordinates data))
      (fun _ _ => 0) (fun _ => 0)
      (chart.scaledCoordinateSource data limit drift regularizer forcing limitScale)
      (limit ∘ chart.chart.symm) (fun direction => partialD direction (limit ∘ chart.chart.symm)) := by
  have htargetRegion := hsubset.trans htarget
  have hcoordinateLimit : ContDiffOn ℝ 1 (limit ∘ chart.chart.symm) region := by
    intro point hpoint
    have hinverse : ContMDiffAt 𝓘(ℝ, SpatialPoint) (𝓡∂ 3) 1 chart.chart.symm point :=
      (chart.inverse_smooth.contMDiffAt
        (chart.chart.open_target.mem_nhds (htargetRegion hpoint))).of_le (by simp)
    have hcomposition := (hlimit.contMDiffAt (x := chart.chart.symm point)).comp point hinverse
    exact hcomposition.contDiffAt.contDiffWithinAt
  have hcoefficient : ContinuousOn (weightedInverseMetric (chart.metricInCoordinates data)) region := by
    intro point hpoint
    exact (weightedInverseMetric_contDiffAt
      (chart.metricInCoordinates_contDiffAt data (htargetRegion hpoint))
      (chart.metricInCoordinates_posDef data (htargetRegion hpoint)).det_pos).continuousAt.continuousWithinAt
  have hderivativeRestriction (testCompact : Set SpatialPoint) (_htestCompact : IsCompact testCompact)
      (htestSubset : testCompact ⊆ region) : TendstoUniformlyOn
      (fun index => fderiv ℝ (sequence index ∘ chart.chart.symm))
      (fderiv ℝ (limit ∘ chart.chart.symm)) atTop testCompact := by
    have hlimitDerivative := (hderivatives.mono (htestSubset.trans hsubset)).congr_right
      (fun point hpoint => fderivWithin_of_mem_nhds (hneighborhood point (htestSubset hpoint)))
    apply hlimitDerivative.congr
    exact Eventually.of_forall fun index point hpoint =>
      fderivWithin_of_mem_nhds (hneighborhood point (htestSubset hpoint))
  apply localWeakSol_limit_of_C1_convergence hregion
    (weightedInverseMetric (chart.metricInCoordinates data)) hcoefficient
    (fun index => sequence index ∘ chart.chart.symm) (limit ∘ chart.chart.symm)
    (fun index => chart.scaledCoordinateSource data (sequence index) drift regularizer forcing (scales index))
    (chart.scaledCoordinateSource data limit drift regularizer forcing limitScale)
    hsequence hcoordinateLimit
  · filter_upwards [hsequenceIntrinsic] with index hindex
    exact chart.scaledCoordinateSource_continuousOn data (sequence index) drift regularizer forcing
      (scales index) hdrift hregularizer hforcing region htargetRegion
      (fun point hpoint => hindex point (hsubset hpoint))
  · exact chart.scaledCoordinateSource_continuousOn_of_C1 data limit drift regularizer forcing
      limitScale hdrift hregularizer hforcing region hregion htargetRegion hlimit
  · intro testCompact htestCompact htestSubset direction
    let evaluation : (SpatialPoint →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single direction (1 : ℝ))
    exact evaluation.uniformContinuous.comp_tendstoUniformlyOn
      (hderivativeRestriction testCompact htestCompact htestSubset)
  · intro testCompact htestCompact htestSubset
    exact chart.scaledCoordinateSource_tendstoUniformlyOn_of_fderiv data drift regularizer forcing
      hdrift hregularizer hforcing testCompact htestCompact (htestSubset.trans htargetRegion)
      sequence limit scales limitScale
      (hsequenceIntrinsic.mono fun index hindex point hpoint =>
        (hindex point ((htestSubset.trans hsubset) hpoint)).mdifferentiableAt (by norm_num))
      (fun _ _ => hlimit.mdifferentiableAt one_ne_zero)
      (hderivativeRestriction testCompact htestCompact htestSubset) hscales
  · exact hequation

end

end JSPPenrose
